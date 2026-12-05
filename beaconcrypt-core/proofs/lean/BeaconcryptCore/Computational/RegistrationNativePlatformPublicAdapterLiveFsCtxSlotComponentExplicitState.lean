-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentReadRestoration
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer

/-! Exact algebra exposes each existing stateful query as its original request and complete before-state, returning the original reply and complete reached state. This proof representation neither changes an executable oracle interface nor adds a query, draw or interpretation. The Boolean marker is separate bookkeeping and can be forgotten without erasing any underlying state. -/
open CoreModels Aeneas OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState
variable {I S A : Type} {spec : OracleSpec I}
variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- The reply of an existing query contains its complete returned state; the request carries its complete before-state. No finiteness or equality test is imposed on either carrier. -/
def Spec (spec : OracleSpec I) (S : Type) : OracleSpec (spec.Domain × S) :=
  fun query => spec.Range query.1 × S

/-- The free representation asks exactly one existing request with its current state and accepts the actual reply/poststate pair. -/
def queries : QueryImpl spec (StateT S (OracleComp (Spec spec S))) :=
  fun query before => (Spec spec S).query (query, before)

/-- Running the original handler at the supplied complete state is the entire interpretation of a represented request. -/
def implementation (impl : QueryImpl spec (StateT S m)) : QueryImpl (Spec spec S) m :=
  fun query => (impl query.1).run query.2

/-- Exact full-run algebra, including every adaptive reply and reached state; no output-only projection is used. -/
theorem program_run (impl : QueryImpl spec (StateT S m)) (work : OracleComp spec A) (before : S) :
    simulateQ (implementation impl) ((simulateQ queries work).run before) =
      (simulateQ impl work).run before := by
  exact simulateQ_StateT_compose queries (implementation impl) impl
    (fun query state => by
      change simulateQ (implementation impl) ((Spec spec S).query (query, state)) = _
      rw [simulateQ_spec_query]
      rfl) work before

/-- The bookkeeping bit records whether the existing query was marked at its actual before-state, retaining the original complete reply/poststate. -/
def marked (prot : spec.Domain → S → Bool) (impl : QueryImpl spec (StateT S m)) :
    QueryImpl spec (StateT (S × Bool) m) :=
  fun query before => (fun result => (result.1, (result.2, before.2 || prot query before.1))) <$>
    (impl query).run before.1

/-- Forgetting only the bookkeeping bit preserves the complete original result and reached state. -/
theorem marked_forget (prot : spec.Domain → S → Bool) (impl : QueryImpl spec (StateT S m))
    (work : OracleComp spec A) (before : S) (flag : Bool) :
    Prod.map id Prod.fst <$> (simulateQ (marked prot impl) work).run (before, flag) =
      (simulateQ impl work).run before := by
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq (marked prot impl) impl Prod.fst
  intro query state
  simp only [marked, StateT.run, Functor.map_map, Prod.map_def, id_eq]
  exact id_map' _

/-- The original protected-query tracker on represented requests is exactly the stateful marker on original requests, preserving the entire returned result/state/bit tuple. This is structural full-run equality, with no probability-zero or final-event premise. -/
theorem track_run (prot : spec.Domain → S → Bool) (impl : QueryImpl spec (StateT S ProbComp))
    (work : OracleComp spec A) (before : S) (flag : Bool) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.track
      (fun query => prot query.1 query.2) (implementation impl))
      ((simulateQ queries work).run before)).run flag =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ (marked prot impl) work).run (before, flag) := by
  exact simulateQ_StateT_StateT_compose queries
    (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.track
      (fun query => prot query.1 query.2) (implementation impl))
    (marked prot impl)
    (fun query state mark => by
      change (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.track
        (fun query => prot query.1 query.2) (implementation impl))
        ((Spec spec S).query (query, state))).run mark = _
      rw [simulateQ_spec_query]
      simp only [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.track,
        implementation, marked, StateT.run, Functor.map_map]
      rfl)
    work before flag

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.Spec' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.Spec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.queries' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.implementation' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.implementation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.program_run' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.program_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.marked' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.marked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.marked_forget' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.marked_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.track_run' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.track_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.Spec excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.CtxRomAuth.ctxSeal]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.queries includes [
  OracleSpec.query]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.implementation includes [
  StateT.run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.program_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.implementation,
  simulateQ_StateT_compose]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.marked_forget includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.marked,
  OracleComp.map_run_simulateQ_eq_of_query_map_eq]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.track_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.marked,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.track,
  simulateQ_StateT_StateT_compose]
