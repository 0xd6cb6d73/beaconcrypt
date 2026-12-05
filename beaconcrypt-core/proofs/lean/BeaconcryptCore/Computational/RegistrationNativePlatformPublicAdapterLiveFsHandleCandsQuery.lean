-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCandsPublic
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCandsRead
import VCVio.OracleComp.QueryTracking.QueryBound
/-! The original public read predicate bounds the final observation count of the adaptive client. Public commands cost zero observations and every attempted read costs at most one, independently of the Word interpreter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
variable {source : RegistrationNativeMldsa.Source} {KemSK Root ObsT WordState : Type}

theorem query_observations
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT WordState ProbComp))
    (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P).Domain)
    (before : StateG Root source KemSK) (privateState : WordState)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P).Range query × (StateG Root source KemSK × WordState))
    (supported : result ∈ support ((stack (ledgerG lastOf crypto serverKid bounds refused) word query).run
      (before, privateState))) :
    result.2.1.history.observations.length ≤ before.history.observations.length +
      (if query.isRight = true then 1 else 0) := by
  cases query with
  | inl query =>
    simpa using (congrArg List.length
      (public_observations word lastOf crypto serverKid bounds query (before, privateState) result supported)).le
  | inr request =>
    rcases OracleComp.mem_support_map_peel _ _ supported with ⟨actual, first, rfl⟩
    simpa using read_observations word refused request before privateState actual first
/-- The original adaptive read allowance bounds final history length under any stateful Word service. -/
theorem history_bound {Value : Type}
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT WordState ProbComp))
    (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P) Value) (qRead : Nat)
    (bounded : work.IsQueryBoundP (fun query => query.isRight = true) qRead)
    (before : StateG Root source KemSK × WordState) :
    ∀ result ∈ support ((simulateQ (stack (ledgerG lastOf crypto serverKid bounds refused) word) work).run before),
      result.2.1.history.observations.length ≤ before.1.history.observations.length + qRead := by
  apply IsQueryBoundP.cost_le_of_mem_support_run_simulateQ
    (impl := stack (ledgerG lastOf crypto serverKid bounds refused) word)
    (p := fun query => query.isRight = true)
    (fun state : StateG Root source KemSK × WordState => state.1.history.observations.length)
  · intro query counted state reached supported
    simpa only [counted, ite_true] using
      query_observations word lastOf crypto serverKid bounds refused query state.1 state.2 reached supported
  · intro query uncounted state reached supported
    simpa only [uncounted, Bool.false_eq_true, ite_false, Nat.add_zero] using
      query_observations word lastOf crypto serverKid bounds refused query state.1 state.2 reached supported
  · exact bounded

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.query_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.query_observations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.history_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.history_bound
