//! Identify native concurrent operations by their defining library and trait.

use crate::verus_items::{RustItem, get_rust_item};
use rustc_middle::ty::{GenericArgsRef, TyCtxt, TyKind};
use rustc_span::{Symbol, def_id::DefId};
use vir::resource::memory::{concurrency::Operation, synchronization::flow};

/// Resolve the public standard join type even when it appears only in a size
/// query. The real Mutex diagnostic item anchors the standard library crate;
/// the final resolved type must also match its reviewed Rust item identity.
pub(super) fn standard_join_handle(tcx: TyCtxt<'_>) -> Option<DefId> {
    let mutex = tcx.get_diagnostic_item(Symbol::intern("Mutex"))?;
    let root = DefId { krate: mutex.krate, index: rustc_span::def_id::CRATE_DEF_INDEX };
    let thread = tcx
        .module_children(root)
        .iter()
        .find(|item| item.ident.name.as_str() == "thread")?
        .res
        .opt_def_id()?;
    let handle = tcx
        .module_children(thread)
        .iter()
        .find(|item| item.ident.name.as_str() == "JoinHandle")?
        .res
        .opt_def_id()?;
    (get_rust_item(tcx, handle) == Some(RustItem::ThreadJoinHandle)).then_some(handle)
}

pub(crate) fn operation<'tcx>(
    tcx: TyCtxt<'tcx>,
    id: DefId,
    arguments: GenericArgsRef<'tcx>,
) -> Option<Operation> {
    let diagnostic = |name| tcx.is_diagnostic_item(Symbol::intern(name), id);
    if diagnostic("verus::vstd::thread::spawn") {
        return Some(Operation::VstdSpawn);
    }
    if diagnostic("verus::vstd::thread::JoinHandle::join") {
        return Some(Operation::VstdJoin);
    }
    if get_rust_item(tcx, id) == Some(RustItem::ThreadSpawn) {
        return Some(Operation::StdSpawn);
    }
    let (receiver, defining_trait) = if let Some(imp) = tcx.impl_of_assoc(id) {
        (
            tcx.type_of(imp).skip_binder(),
            tcx.trait_impl_of_assoc(id).map(|imp| tcx.impl_trait_ref(imp).skip_binder().def_id),
        )
    } else {
        (arguments.types().next()?, Some(tcx.trait_of_assoc(id)?))
    };
    let TyKind::Adt(adt, _) = receiver.kind() else { return None };
    let name = tcx.item_name(id);
    if get_rust_item(tcx, adt.did()) == Some(RustItem::ThreadJoinHandle)
        && defining_trait.is_none()
        && name.as_str() == "join"
    {
        return Some(Operation::StdJoin);
    }
    if !tcx.is_diagnostic_item(Symbol::intern("Arc"), adt.did()) {
        return None;
    }
    match (defining_trait, name.as_str()) {
        (None, "new") => Some(Operation::ArcNew),
        (None, "into_inner") => Some(Operation::ArcIntoInner),
        (Some(tr), "clone") if Some(tr) == tcx.lang_items().clone_trait() => {
            Some(Operation::ArcClone)
        }
        (Some(tr), "deref") if Some(tr) == tcx.lang_items().deref_trait() => {
            Some(Operation::ArcBorrow)
        }
        (Some(tr), "drop") if Some(tr) == tcx.lang_items().drop_trait() => Some(Operation::ArcDrop),
        _ => None,
    }
}

/// Type checking sees proof uses that disappear from executable closures.
/// Keep ambiguous captures, including any covering a wider executable access.
struct CaptureUse {
    /// Source binding, shared by all disjoint field captures of one variable.
    root: rustc_hir::HirId,
    /// Field accesses up to the first adjustment or other indirect access.
    path: Vec<flow::Projection>,
    /// Unknown erasure is treated as an executable use.
    runtime: bool,
}

fn capture_uses<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: rustc_hir::BodyId,
    erasure: &rustc_mir_build_verus::verus::VerusErasureCtxt,
) -> Vec<CaptureUse> {
    use rustc_hir::{
        self as hir,
        def::Res,
        intravisit::{self, Visitor},
    };

    struct Uses<'a, 'tcx> {
        tcx: TyCtxt<'tcx>,
        erasure: &'a rustc_mir_build_verus::verus::VerusErasureCtxt,
        /// The same syntax boundaries used for complete proof erasure.
        detection: Option<std::sync::Arc<identify_ghost_code::GhostDetectionCtxt>>,
        /// Even executable operands disappear inside a proof expression.
        ghost: bool,
        captures: Vec<CaptureUse>,
    }

    impl<'tcx> Visitor<'tcx> for Uses<'_, 'tcx> {
        type NestedFilter = rustc_middle::hir::nested_filter::OnlyBodies;

        fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
            self.tcx
        }

        fn visit_stmt(&mut self, stmt: &'tcx hir::Stmt<'tcx>) {
            let outer = self.ghost;
            self.ghost |= self.detection.as_ref().is_some_and(|d| {
                d.is_ghost_stmt(self.tcx, stmt, |expr| {
                    identify_ghost_code::expr_callee(
                        self.tcx.typeck(expr.hir_id.owner.def_id),
                        expr,
                    )
                })
            });
            intravisit::walk_stmt(self, stmt);
            self.ghost = outer;
        }

        fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
            let outer = self.ghost;
            let typeck = self.tcx.typeck(expr.hir_id.owner.def_id);
            self.ghost |= self.detection.as_ref().is_some_and(|d| {
                d.is_ghost_expr(self.tcx, expr, identify_ghost_code::expr_callee(typeck, expr))
            });
            if let hir::ExprKind::Closure(closure) = expr.kind
                && self.erasure.bodies.get(&closure.def_id).is_some_and(|body| !body.runtime)
            {
                self.ghost = true;
            }
            if let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = expr.kind
                && let Res::Local(root) = path.res
            {
                let mut path = Vec::new();
                for (_, parent) in self.tcx.hir_parent_iter(expr.hir_id) {
                    let hir::Node::Expr(field) = parent else { break };
                    let hir::ExprKind::Field(base, _) = field.kind else { break };
                    if !typeck.expr_adjustments(base).is_empty() {
                        break;
                    }
                    let Some(index) = typeck.opt_field_index(field.hir_id) else { break };
                    path.push(flow::Projection::Field(index.index()));
                }
                self.captures.push(CaptureUse {
                    root,
                    path,
                    runtime: !self.ghost
                        && self.erasure.runtime_locals.get(&expr.hir_id) != Some(&false),
                });
            }
            intravisit::walk_expr(self, expr);
            self.ghost = outer;
        }
    }

    // Nested executable closures also require the enclosing closure to carry
    // their captures, even if they are the only users of a binding.
    let mut uses = Uses {
        tcx,
        erasure,
        detection: identify_ghost_code::get_ghost_detection_ctxt(),
        ghost: false,
        captures: Vec::new(),
    };
    uses.visit_body(tcx.hir_body(body));
    uses.captures
}

/// Keep the original MIR field indices when filtering proof-only captures.
pub(super) fn closure(
    ctxt: &crate::context::Context<'_>,
    owner: rustc_span::def_id::LocalDefId,
    span: &vir::messages::Span,
) -> Result<vir::resource::memory::concurrency::Closure, vir::ast::VirErr> {
    use rustc_hir::{ExprKind, Node};
    use rustc_middle::ty;
    use vir::resource::memory::concurrency::{Capture, CaptureMode, Closure};
    let tcx = ctxt.tcx;
    let Node::Expr(expr) = tcx.hir_node_by_def_id(owner) else {
        return Err(vir::messages::error(span, "worker capture analysis requires a closure body"));
    };
    let ExprKind::Closure(source) = expr.kind else {
        return Err(vir::messages::error(
            span,
            "worker capture analysis requires a closure expression",
        ));
    };
    let typeck = tcx.typeck(owner);
    let ty::Closure(_, args) = typeck.expr_ty(expr).kind() else {
        return Err(vir::messages::error(span, "worker requires a concrete synchronous closure"));
    };
    let enclosing = tcx.hir_get_parent_item(expr.hir_id).def_id;
    let erasure = rustc_mir_build_verus::verus::get_verus_erasure_ctxt_option(enclosing)
        .ok_or_else(|| vir::messages::error(span, "missing worker erasure information"))?;
    let uses = capture_uses(tcx, source.body, &erasure);
    let original = tcx.closure_captures(owner);
    let capture_paths = |place: &rustc_middle::hir::place::Place<'_>| {
        use rustc_middle::hir::place::{PlaceBase, ProjectionKind};
        let PlaceBase::Upvar(root) = place.base else { return None };
        let mut typ = place.base_ty;
        let mut path = Vec::new();
        for projection in &place.projections {
            match projection.kind {
                ProjectionKind::Deref => path.push(flow::Projection::Deref),
                ProjectionKind::Field(field, variant) => {
                    if matches!(typ.kind(), ty::Adt(adt, _) if adt.is_enum()) {
                        path.push(flow::Projection::Variant(variant.index()));
                    }
                    path.push(flow::Projection::Field(field.index()));
                }
                _ => return None,
            }
            typ = projection.ty;
        }
        Some((root.var_path.hir_id, path))
    };
    let types = args.as_closure().upvar_tys();
    if original.len() != types.len() {
        return Err(vir::messages::error(span, "incomplete compiler capture type information"));
    }
    let mut captures = Vec::new();
    for (index, (capture, typ)) in original.iter().zip(types).enumerate() {
        let (root, path) = capture_paths(&capture.place).ok_or_else(|| {
            vir::messages::error(span, "unsupported executable capture projection")
        })?;
        let mut matching = uses
            .iter()
            .filter(|usage| {
                usage.root == root
                    && (path.starts_with(&usage.path) || usage.path.starts_with(&path))
            })
            .peekable();
        if erasure.runtime_binders.get(&root) == Some(&false)
            || (matching.peek().is_some() && matching.all(|usage| !usage.runtime))
        {
            continue;
        }
        let source = crate::rust_to_vir_base::local_to_var(&capture.var_ident, root.local_id);
        let mut projection = Vec::new();
        if args.as_closure().kind() != ty::ClosureKind::FnOnce {
            projection.push(flow::Projection::Deref);
        }
        projection.push(flow::Projection::Field(index));
        let body_place = Some(flow::Place { local: 1, projection });
        let mode = match capture.info.capture_kind {
            ty::UpvarCapture::ByValue
                if tcx
                    .type_is_copy_modulo_regions(ty::TypingEnv::post_analysis(tcx, owner), typ) =>
            {
                CaptureMode::Copy
            }
            ty::UpvarCapture::ByValue => CaptureMode::Move,
            ty::UpvarCapture::ByRef(_) => CaptureMode::Borrow,
            _ => return Err(vir::messages::error(span, "unsupported worker capture kind")),
        };
        let convert = |typ| {
            crate::rust_to_vir_base::mid_ty_to_vir(
                tcx,
                &ctxt.verus_items,
                None::<&mut std::collections::HashMap<_, _>>,
                owner.to_def_id(),
                expr.span,
                typ,
                None,
            )
        };
        let source_typ = convert(&capture.place.base_ty)?;
        let typ = convert(&typ)?;
        captures.push(Capture { source, source_typ, projection: path, typ, mode, body_place });
    }
    let function = |id| std::sync::Arc::new(vir::ast::FunX { path: ctxt.def_id_to_vir_path(id) });
    let body = super::cleanup::lower(tcx, owner, &function, &|span| ctxt.spans.to_air_span(span));
    Ok(Closure {
        id: owner.local_def_index.index(),
        function: function(owner.to_def_id()),
        kind: match args.as_closure().kind() {
            ty::ClosureKind::Fn => vir::ast::ClosureKind::Fn,
            ty::ClosureKind::FnMut => vir::ast::ClosureKind::FnMut,
            ty::ClosureKind::FnOnce => vir::ast::ClosureKind::FnOnce,
        },
        span: span.clone(),
        captures,
        by_move: matches!(source.capture_clause, rustc_hir::CaptureBy::Value { .. }),
        copy: tcx.type_is_copy_modulo_regions(
            ty::TypingEnv::post_analysis(tcx, owner),
            typeck.expr_ty(expr),
        ),
        body,
    })
}
