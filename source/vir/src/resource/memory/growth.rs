//! Erased, verifier-owned allocation state and operation scheduling.
//!
//! A reservation lower bound and a retained-byte upper bound are deliberately
//! distinct. Borrowed inputs need not expose their allocation size: the caller
//! keeps paying for entry storage while the callee funds additional slots.

use super::contracts;
use super::symbolic::assign;
use crate::ast::*;
use crate::ast_util::*;
use crate::messages::Span;
use std::collections::HashMap;
use std::sync::Arc;

#[derive(Clone)]
pub(super) struct VectorState {
    /// A local constructor starts with exact slots and bytes in this model.
    /// Call summaries and borrowed inputs can carry independent bounds.
    pub(super) local_constructor: bool,
    /// Guaranteed explicitly reserved element slots.
    pub(super) capacity: Expr,
    /// Slots occupied by a parameter on entry are already funded by its caller.
    /// This private accounting baseline never promises a reservation to callees.
    pub(super) entry_length: Option<Expr>,
    /// Initial reservation remains a lower bound because supported operations never shrink.
    pub(super) minimum: Expr,
    /// A uniform reservation candidate inherited from a runtime ownership class.
    /// Kept separate from this allocation's actual reservation state.
    pub(super) uniform_minimum: Option<Expr>,
    /// Direct pushes require length-dependent loop bounds; helper effects have stable bounds.
    pub(super) pushes: usize,
    /// Scheduled mutations that can decrease this backing across a loop.
    pub(super) removals: usize,
    /// Inline model size of one element, excluding its owned allocations.
    pub(super) element: u64,
    /// An inferred entry reservation whose no-growth uses are checked by Verus.
    pub(super) reserved: bool,
    /// Logical length used to bound retained slot charges in loop proofs.
    pub(super) sequence_length: Option<Expr>,
    /// Compiler-owned length of a vector moved into a local mutex. Only checked
    /// payload operations may write this variable.
    pub(super) protected_length: Option<Expr>,
    /// Removal permanently disables append-only length bounds, including after
    /// later pushes and across branches analyzed in either order.
    pub(super) append_only: bool,
    /// Earlier loop visits may have allocated backing before this body point.
    pub(super) loop_backing: bool,
    /// Container-independent byte state and allocation identity.
    pub(super) backing: super::allocations::RetainedAllocation,
}

#[derive(Default)]
pub(super) struct Growth {
    /// Scope-relative checks retained until the actual worker phases are available.
    pub(super) scoped_checks: std::collections::BTreeMap<
        Option<super::workers::WorkerId>,
        Vec<super::checkpoints::ScopedCheck>,
    >,
    /// Spawn sites and every normal or early exit of a section containing workers.
    pub(super) worker_sections:
        std::collections::BTreeMap<crate::messages::AstId, super::sections::WorkerSection>,
    /// A worker without its own budgeted section cannot query its publisher's history.
    pub(super) ancestor_query: Option<Span>,
    /// A populated permissioned cell was destroyed without extracting its payload.
    pub(super) unreclaimed_cell: Option<Span>,
    /// Proof positions immediately after a block’s final statement, before
    /// its locals leave scope. Source blocks with an explicit tail use its span.
    pub(super) holder_exits: HashMap<crate::messages::AstId, Span>,
    /// Coordinator observations that must share a checked mutex history.
    pub(super) protected_observations: std::collections::BTreeMap<
        super::shared::RootId,
        Vec<super::synchronization::versions::Observation>,
    >,
    /// Canonical contents still in the publisher's scope when a fixed worker
    /// receives a shared handle. Each observation is checked at its own spawn.
    pub(super) protected_seeds: std::collections::BTreeMap<
        (super::workers::WorkerId, super::shared::RootId),
        super::synchronization::versions::Publication,
    >,
    /// Roots whose contents have been supplied by an acquisition-relative
    /// worker input. A fixed total follows from the payload type on every
    /// acquisition. Dynamic contents require a state observation for pricing.
    pub(super) versioned_shared: std::collections::BTreeMap<super::shared::RootId, Option<u64>>,
    /// A peer running at a checkpoint can be published later in source order.
    /// Resolve these observations when all checked workers are known.
    pub(super) protected_checkpoints: Vec<super::shared::phases::Checkpoint>,
    /// Source-derived outstanding strong claims on coordinator-owned backing.
    pub(super) indexed_shared:
        std::collections::BTreeMap<super::shared::RootId, super::workers::Claims>,
    /// Body templates actually transported into runtime ownership forests.
    pub(super) retained_worker_families: std::collections::BTreeSet<super::workers::WorkerId>,
    /// Worker families observed entering each local handle forest. Membership
    /// at extraction and the resulting loop-count candidates are checked.
    pub(super) forest_families:
        std::collections::BTreeMap<VarIdent, std::collections::BTreeSet<super::workers::WorkerId>>,
    /// Full frozen identity of a constructed or collected allocation from a repeated site.
    pub(super) shared_occurrences: std::collections::BTreeMap<super::shared::RootId, Expr>,
    /// Canonical allocation site captured by each retained occurrence family.
    pub(super) occurrence_roots:
        std::collections::BTreeMap<super::workers::WorkerId, super::shared::RootId>,
    /// Paths of strong links from a transported outer allocation to fixed
    /// coordinator-owned roots. The worker record selects the publication family.
    pub(super) occurrence_links: std::collections::BTreeMap<
        super::workers::WorkerId,
        std::collections::BTreeMap<super::heap::OwnerPath, super::shared::RootId>,
    >,
    /// Direct payload handle described by each family's publication record.
    pub(super) payload_handles:
        std::collections::BTreeMap<super::workers::WorkerId, super::workers::PayloadHandle>,
    /// Inner allocation site independently reserved by each worker family carrying a wrapper.
    pub(super) nested_peers:
        std::collections::BTreeMap<super::workers::WorkerId, super::shared::RootId>,
    /// Selected inner identity of a privately grouped Arc. Extraction separates
    /// the child's bytes only after the outer handle proves exclusive.
    pub(super) grouped_inners: std::collections::BTreeMap<super::shared::RootId, Expr>,
    /// Reservations for peers that share a visit's backing with its carrying handle.
    pub(super) occurrence_peers:
        std::collections::BTreeMap<super::shared::RootId, super::workers::Peers>,
    /// Empty charges reserved at loop entry for constructors whose backing
    /// may outlive the publisher's local handles. Actual publication claims them.
    pub(super) publication_ledgers:
        std::collections::BTreeMap<u64, super::workers::PublicationSite>,
    /// Outstanding reservations transferred from a worker into a named result.
    pub(super) peer_results:
        std::collections::BTreeMap<super::shared::RootId, super::workers::PeerResult>,
    /// Actual back-edge ordinals for active source loops. Occurrence identities
    /// use these observations rather than the number of compiler visits.
    pub(super) loop_occurrences: std::collections::BTreeMap<crate::messages::AstId, Expr>,
    /// Parent coordinates followed by this actor's publication-loop coordinates.
    /// Static WorkerId keys name templates; these expressions name runtime visits.
    pub(super) worker_occurrences:
        std::collections::BTreeMap<super::workers::WorkerId, Vec<(crate::messages::AstId, Expr)>>,
    /// Each visit template has its own caller, selected handle and byte states.
    pub(super) worker_joins: std::collections::BTreeMap<u64, Vec<super::workers::states::Join>>,
    /// Checked independent actor graphs remain available after their handles
    /// are collected. These are effects, not a count of outstanding workers.
    pub(super) worker_executions: std::collections::BTreeMap<
        super::workers::WorkerId,
        std::sync::Arc<super::workers::execution::Execution>,
    >,
    /// A receiving loop is analyzed before its publisher finishes inference.
    /// Keep its obligations until the publishing trace supplies capture expressions.
    pub(super) captured_prefixes: Vec<super::loops::populations::PopulationPrefix>,
    /// Construction-site substitutions available to pending population proofs.
    pub(super) publications: HashMap<VarIdent, Expr>,
    /// Erased loop observations and ordinals do not mutate allocation state.
    /// Argument effect guards must still observe every allocation-state write.
    loop_proof_locals: std::collections::HashSet<VarIdent>,
    /// Read-only loop proof actions, retaining their Arc owners so identity
    /// keys cannot be reused while argument effect guards inspect schedules.
    loop_proof_statements: HashMap<usize, Stmt>,
    /// Construction-epoch capture inputs, independent of ownership snapshots.
    pub(super) environments: super::closures::observations::Environments,
    /// Static publication binders survive branch snapshots; executable events
    /// create occurrences. Historical family entries never count live workers.
    pub(super) worker_families: super::workers::Families,
    /// Structurally checked loops with no local back edge use Verus's existing
    /// nonisolated, no-back-edge proof form and retain their actual entry facts.
    pub(super) single_visit_loops: std::collections::HashSet<u64>,
    /// Explicit exits invalidate head-only facts on break edges. Other loop
    /// instrumentation keeps its established invariant-and-ensures behavior.
    pub(super) exiting_loops: std::collections::HashSet<u64>,
    /// Checked exit predicates are proved on normal completion and every break,
    /// independently of the invariants maintained only at loop heads.
    pub(super) loop_ensures: HashMap<u64, Vec<Expr>>,
    /// Universal sibling and reservation facts are needed only by reusable bodies.
    pub(super) loop_depth: usize,
    /// Checked wrapper position and length at its real next call.
    pub(super) iterator_heads: HashMap<u64, (Expr, Expr)>,
    /// Late-initialized scratch slots in checked wrapper dispatches.
    pub(super) iterator_item_slots: std::collections::HashSet<VarIdent>,
    /// Implicit IntoIterator call sites generated by the for-loop macro.
    pub(super) loop_inputs: std::collections::HashSet<crate::messages::AstId>,
    /// Generated collection loop slots. Ownership is tracked independently.
    pub(super) implicit_collection_loop_slots: std::collections::HashSet<VarIdent>,
    /// Source loop binders surrounding a construction. Their dynamic occurrence
    /// substitutions are required before repeated environments can be published.
    pub(super) loop_regions: Vec<crate::messages::AstId>,
    /// Counted iteration observations admitted in allocation sizes only.
    pub(super) loop_counters: std::collections::HashSet<VarIdent>,
    /// Function-wide demand for runtime-child classification across loops.
    /// A forest built directly in a loop may be consumed by a later helper.
    pub(super) runtime_classification: bool,
    /// Completed scalar translations can supply later allocation observations.
    /// Actual quantities are still snapshotted and checked at each operation.
    pub(super) carried_scalars: std::collections::HashSet<VarIdent>,
    /// Owners paid by an enclosing section cannot supply local release credits.
    pub(super) section_owners: std::collections::HashSet<VarIdent>,
    /// Enclosing allocation identities whose backing belongs to another section ledger.
    pub(super) section_shared: std::collections::BTreeSet<super::shared::RootId>,
    /// Activate proof algebra at each operation, including inside isolated loop queries.
    pub(super) metadata_scopes: std::collections::HashSet<u64>,
    /// Helper-instantiated forests may need requested range or block views.
    /// Direct finite forests use ordinary projection laws without extra seeds.
    pub(super) transferred_views: bool,
    /// Shared entry snapshots let loop frame and sum bounds refer to the same
    /// immutable proof values, including in isolated loop verification queries.
    pub(super) loop_entry: HashMap<u64, HashMap<VarIdent, Expr>>,
    /// Repeated logical observations share one snapshot at a loop invocation.
    /// Progress and length induction must not forget their common entry value.
    pub(super) loop_observations: HashMap<u64, Vec<(Expr, Expr)>>,
    /// All states have function-wide proof scope; executable ownership controls charges.
    pub(super) vectors: Vec<VectorState>,
    /// Independent sums of runtime child allocations, grouped by memory kind.
    pub(super) elements: Vec<super::elements::ElementState>,
    /// Complete next sums used for post-operation peak checks before execution.
    pub(super) element_updates: HashMap<u64, std::collections::BTreeMap<usize, Expr>>,
    /// Post-operation reservation checks wait for all branches of the outer
    /// iteration to contribute their common child-class lower bounds.
    pub(super) pending_reservations: Vec<(Span, super::elements::Elements)>,
    /// Enclosing runtime child sums excluded from a section's accounting.
    pub(super) protected_elements: std::collections::HashSet<usize>,
    /// Function-entry declarations for erased proof state.
    pub(super) declarations: Vec<Stmt>,
    /// Capture allocation facts before checks and before consuming their sources.
    pub(super) before: HashMap<u64, Vec<Stmt>>,
    /// Snapshot the next state after checks, before executing the operation.
    pub(super) updates: HashMap<u64, Vec<Stmt>>,
    /// Consumer observations that depend on a value just produced by this
    /// operand. Run after its own commits and include them in argument effect checks.
    pub(super) operand_observations: HashMap<u64, Vec<Stmt>>,
    /// Commit snapshots after the operation and its argument evaluation.
    pub(super) after: HashMap<u64, Vec<Stmt>>,
    /// Inductive resource invariants generated for each loop.
    pub(super) loops: HashMap<u64, Vec<Expr>>,
    /// Immutable shared-slice bindings whose lengths stay fixed through a section.
    pub(super) immutable_slices: std::collections::HashSet<VarIdent>,
    /// Backing charge on entry to each active section, outermost first.
    pub(super) section_backings: HashMap<usize, Vec<Expr>>,
}

pub(super) fn select(span: &Span, condition: Expr, yes: Expr, no: Expr) -> Expr {
    SpannedTyped::new(span, &int_typ(), ExprX::If(condition, yes, Some(no)))
}

/// Source-visible element storage. A push does not change the reservation,
/// and an empty vector still owns the slots requested by its constructor.
pub(super) fn slots_bytes(span: &Span, reservation: Expr, length: Expr, element: u64) -> Expr {
    contracts::multiply(
        span,
        contracts::maximum(span, reservation, length),
        contracts::literal(span, element),
    )
}

/// A push inside the explicit reservation leaves the charge untouched.
pub(super) fn push_bytes(
    span: &Span,
    bytes: Expr,
    reservation: Expr,
    length: Expr,
    element: u64,
) -> Expr {
    select(
        span,
        mk_ineq(span, &length, &reservation, InequalityOp::Lt),
        bytes.clone(),
        contracts::add(span, bytes, contracts::literal(span, element)),
    )
}

/// Removing a slot releases bytes only above the reservation. A partial
/// descriptor can reach zero before the caller's separately owned storage.
pub(super) fn pop_bytes(
    span: &Span,
    bytes: Expr,
    reservation: Expr,
    length: Expr,
    element: u64,
) -> Expr {
    if element == 0 || contracts::constant(&bytes) == Some(0) {
        return bytes;
    }
    let remainder = contracts::subtract(span, bytes.clone(), contracts::literal(span, element));
    select(
        span,
        mk_ineq(span, &length, &reservation, InequalityOp::Le),
        bytes,
        contracts::maximum(span, contracts::literal(span, 0), remainder),
    )
}

/// Update a descriptor that can exclude caller-owned storage. Apply just the
/// change in occupied slots above the reservation. A removal cannot release
/// bytes belonging to an enclosing owner.
pub(super) fn resize_bytes(
    span: &Span,
    bytes: Expr,
    reservation: Expr,
    old_len: Expr,
    new_len: Expr,
    element: u64,
) -> Expr {
    let before = slots_bytes(span, reservation.clone(), old_len, element);
    let after = slots_bytes(span, reservation, new_len, element);
    contracts::maximum(
        span,
        contracts::literal(span, 0),
        contracts::add(span, bytes, contracts::subtract(span, after, before)),
    )
}

/// A section owns the increase above its entry charge. The difference is
/// also bounded by the current backing in an isolated loop proof.
pub(super) fn section_bytes(span: &Span, current: Expr, entry: Expr) -> Expr {
    let increase = contracts::subtract(span, current.clone(), entry);
    contracts::maximum(
        span,
        contracts::literal(span, 0),
        contracts::minimum(span, current, increase),
    )
}

impl VectorState {
    pub(super) fn funded_slots(&self, span: &Span) -> Expr {
        match &self.entry_length {
            Some(entry) => contracts::maximum(span, self.capacity.clone(), entry.clone()),
            None => self.capacity.clone(),
        }
    }

    pub(super) fn appended_bytes(&self, span: &Span, length: &Expr, floor: Expr) -> Expr {
        let slots = slots_bytes(span, self.minimum.clone(), length.clone(), self.element);
        // This already includes the local constructor's original reservation.
        if self.local_constructor && contracts::constant(&floor) == Some(0) {
            return slots;
        }
        contracts::maximum(
            span,
            contracts::maximum(span, self.backing.initial_bytes.clone(), floor),
            slots,
        )
    }
}

impl Growth {
    pub(super) fn zero_forests(&self) -> std::collections::HashSet<VarIdent> {
        let mut forests = HashMap::new();
        for state in &self.elements {
            if let ExprX::Var(name) = &state.records.x {
                *forests.entry(name.clone()).or_insert(true) &= state.unchanged_zero();
            }
        }
        forests.into_iter().filter_map(|(name, zero)| zero.then_some(name)).collect()
    }

    /// Incoming descriptors are absent from local charges. A restored owner
    /// can therefore own real input storage while contributing zero here.
    pub(super) fn owner_zero_charge(&self, owner: &super::heap::Owner) -> bool {
        owner.bytes == 0
            && (owner.dynamic.is_none()
                || if let Some(id) = owner.vector {
                    let backing = &self.vectors[id].backing;
                    !self.vectors[id].loop_backing
                        && !backing.changed
                        && contracts::constant(&backing.initial_bytes) == Some(0)
                } else {
                    owner
                        .extent
                        .as_ref()
                        .is_some_and(|extent| contracts::constant(extent) == Some(0))
                })
            && owner.elements.as_ref().is_none_or(|elements| elements.zero_charge(self))
            && owner.children.values().all(|child| self.owner_zero_charge(child))
    }

    /// Proof counters that remain zero throughout this body. Use only states
    /// without allocating writes: partitioning may remove descriptors but
    /// cannot introduce a charge. These facts keep input lifetime profiles
    /// independent of unnecessary symbolic zero-byte counters.
    pub(super) fn zero_charges(&self) -> std::collections::HashSet<VarIdent> {
        self.vectors
            .iter()
            .filter(|state| {
                !state.backing.changed
                    && contracts::constant(&state.backing.initial_bytes) == Some(0)
            })
            .map(|state| &state.backing.bytes)
            .chain(
                self.elements
                    .iter()
                    .filter(|state| state.unchanged_zero())
                    .map(|state| &state.bytes),
            )
            .filter_map(|value| match &value.x {
                ExprX::Var(name) => Some(name.clone()),
                _ => None,
            })
            .collect()
    }

    /// Express a committed allocation charge in pre-operation variables. Follow
    /// snapshot assignments in execution order; reading the current counter
    /// would omit allocations retained by the operation being summarized.
    pub(super) fn after_value(&self, span: &Span, value: &Expr) -> Expr {
        let mut values = HashMap::new();
        for statement in self
            .updates
            .get(&span.id)
            .into_iter()
            .flatten()
            .chain(self.after.get(&span.id).into_iter().flatten())
        {
            if let StmtX::Expr(expr) = &statement.x
                && let ExprX::Assign { place, rhs, .. } = &expr.x
                && let PlaceX::Local(name) = &place.x
            {
                let rhs = crate::ast_visitor::map_expr_visitor(rhs, &|expr| {
                    Ok(match &expr.x {
                        ExprX::Var(name) => {
                            values.get(name).cloned().unwrap_or_else(|| expr.clone())
                        }
                        _ => expr.clone(),
                    })
                })
                .expect("substitute allocation snapshots");
                values.insert(name.clone(), rhs);
            }
        }
        crate::ast_visitor::map_expr_visitor(value, &|expr| {
            Ok(match &expr.x {
                ExprX::Var(name) => values.get(name).cloned().unwrap_or_else(|| expr.clone()),
                _ => expr.clone(),
            })
        })
        .expect("substitute committed allocation values")
    }

    pub(super) fn register_loop_proof_local(&mut self, value: &Expr) {
        let ExprX::Var(name) = &value.x else { unreachable!("loop proof local") };
        self.loop_proof_locals.insert(name.clone());
    }

    /// Schedule a read-only loop proof without classifying it as an allocation
    /// transition. Allocation-state assignments must use the ordinary schedule.
    pub(super) fn before_loop_proof(&mut self, span: &Span, statement: Stmt) {
        self.loop_proof_statements.insert(Arc::as_ptr(&statement) as usize, statement.clone());
        self.before.entry(span.id).or_default().push(statement);
    }

    /// Count allocation-affecting actions independently of erased loop bookkeeping.
    /// Unknown statement forms remain effects so the argument guard fails closed.
    pub(super) fn revision(&self) -> usize {
        self.before
            .values()
            .chain(self.updates.values())
            .chain(self.operand_observations.values())
            .flatten()
            .filter(|statement| {
                if self.loop_proof_statements.contains_key(&(Arc::as_ptr(statement) as usize)) {
                    return false;
                }
                let target = match &statement.x {
                    StmtX::Decl { pattern, .. } => match &pattern.x {
                        PatternX::Var(binding) => Some(&binding.name),
                        _ => None,
                    },
                    StmtX::Expr(expr) => match &expr.x {
                        ExprX::Assign { place, .. } => match &place.x {
                            PlaceX::Local(name) => Some(name),
                            _ => None,
                        },
                        _ => None,
                    },
                };
                target.is_none_or(|name| !self.loop_proof_locals.contains(name))
            })
            .count()
    }

    pub(super) fn new_vector(
        &mut self,
        span: &Span,
        capacity: Expr,
        size: super::footprint::Charge<Expr>,
        element: u64,
        input_bytes: Option<u64>,
        allocation: u64,
    ) -> usize {
        let id = self.vectors.len();
        let mut variable = |suffix: &str| {
            let name = VarIdent(
                Arc::new(format!("$memory_{suffix}")),
                VarIdentDisambiguate::VirTemp(id as u64),
            );
            let (value, declaration) = super::symbolic::integer_local(span, name);
            self.declarations.push(declaration);
            value
        };
        let lower = variable("capacity");
        let upper = variable("bytes");
        let next_bytes = variable("next_bytes");
        self.before.entry(span.id).or_default().extend([
            assign(span, &lower, capacity.clone()),
            assign(span, &upper, size.amount.clone()),
        ]);
        self.vectors.push(VectorState {
            local_constructor: false,
            capacity: lower,
            minimum: capacity,
            entry_length: None,
            uniform_minimum: None,
            pushes: 0,
            removals: 0,
            element,
            reserved: false,
            sequence_length: None,
            protected_length: None,
            append_only: true,
            loop_backing: false,
            backing: super::allocations::RetainedAllocation {
                id: allocation,
                kind: size.kind,
                initial_bytes: size.amount,
                bytes: upper,
                next_bytes,
                input_bytes,
                changed: false,
                floor: contracts::literal(span, 0),
            },
        });
        id
    }

    /// These are ordinary checked loop invariants, never assumed summaries.
    pub(super) fn invariants(
        &self,
        span: &Span,
        ids: &[usize],
        allowed: &std::collections::HashSet<VarIdent>,
        fallback: &Expr,
    ) -> Vec<Expr> {
        let mut result = Vec::new();
        for id in ids {
            let state = &self.vectors[*id];
            let zero = contracts::literal(span, 0);
            result.push(if state.local_constructor {
                mk_eq(span, &state.minimum, &state.capacity)
            } else {
                mk_ineq(span, &state.minimum, &state.capacity, InequalityOp::Le)
            });
            result.push(mk_ineq(span, &zero, &state.capacity, InequalityOp::Le));
            result.push(mk_ineq(span, &zero, &state.backing.bytes, InequalityOp::Le));
            if state.local_constructor {
                result.push(mk_ineq(
                    span,
                    &state.backing.initial_bytes,
                    &state.backing.bytes,
                    InequalityOp::Le,
                ));
            }
            let mut in_scope = true;
            let _: Result<(), VirErr> =
                crate::ast_visitor::expr_visitor_check(&state.backing.floor, &mut |_, expr| {
                    if let ExprX::Var(name) = &expr.x {
                        in_scope &= allowed.contains(name);
                    }
                    Ok(())
                });
            // A helper may use a scalar declared inside this loop. Its expression
            // cannot escape into the header; the checked function budget is a
            // sound, in-scope bound for the retained storage.
            let floor = if in_scope { state.backing.floor.clone() } else { fallback.clone() };
            let upper = if let Some(length) = &state.sequence_length {
                state.appended_bytes(span, length, floor)
            } else if state.pushes == 0 {
                contracts::maximum(span, state.backing.initial_bytes.clone(), floor)
            } else {
                fallback.clone()
            };
            result.push(mk_ineq(span, &state.backing.bytes, &upper, InequalityOp::Le));
        }
        result
    }
}

impl super::analysis::Analysis<'_> {
    pub(super) fn retain_vector_growth(
        &mut self,
        span: &Span,
        id: usize,
        replacement: super::footprint::Charge<Expr>,
    ) -> Result<(), VirErr> {
        if let Some((snapshot, commit)) =
            self.growth.vectors[id].backing.retain(span, &replacement)?
        {
            self.growth.vectors[id].pushes += 1;
            self.growth.vectors[id].sequence_length = None;
            self.growth.updates.entry(span.id).or_default().push(snapshot);
            self.growth.after.entry(span.id).or_default().push(commit);
        }
        Ok(())
    }
}

/// Register the proof locals and join-result bindings introduced after mode checking.
/// Rust source identifiers cannot contain `$`, and the internal disambiguator
/// distinguishes these bindings from all user locals.
pub(crate) fn resolution_modes(
    body: &Expr,
    variables: &mut HashMap<VarIdent, Mode>,
    temporaries: &mut HashMap<u64, Mode>,
) {
    let _ = crate::ast_visitor::expr_visitor_check(body, &mut |_, expression| {
        let ExprX::Block(statements, _) = &expression.x else {
            return Ok::<(), VirErr>(());
        };
        for statement in statements.iter() {
            if let StmtX::Decl { pattern, init, mode: Some((mode, _)), .. } = &statement.x {
                if let PatternX::Var(binding) = &pattern.x {
                    if matches!(binding.name.1, VarIdentDisambiguate::VirTemp(_))
                        && binding.name.0.starts_with("$memory_")
                        && (*mode == Mode::Spec
                            || (*mode == Mode::Exec
                                && binding.name.0.as_str() == "$memory_join_result"))
                    {
                        variables.insert(binding.name.clone(), *mode);
                        temporaries.insert(statement.span.id, *mode);
                        if let Some(init) = init {
                            temporaries.insert(init.span.id, *mode);
                        }
                    }
                }
            }
        }
        Ok(())
    });
}

/// An additional slot must fit alongside its receiver. A smaller checked
/// allowance establishes that the helper added no backing charge.
pub(super) fn retained_bound(state: &VectorState, function: &Function, bound: &Expr) -> Expr {
    if state.element == 0 {
        return contracts::literal(&function.span, 0);
    }
    if let (Some(handle), Some(budget)) = (state.backing.input_bytes, contracts::constant(bound)) {
        if u128::from(budget) < u128::from(state.element) + u128::from(handle) {
            return contracts::literal(&function.span, 0);
        }
    }
    bound.clone()
}
