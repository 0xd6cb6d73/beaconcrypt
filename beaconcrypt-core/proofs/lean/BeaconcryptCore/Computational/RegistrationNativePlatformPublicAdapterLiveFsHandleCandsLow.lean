-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer
/-! Public low callbacks preserve the original disclosure observations even when the actual Word service changes its full persistent state. No assumption is made about that service's answers. -/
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

theorem low_observations
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT WordState ProbComp))
    (lastOf : ObsT → Option Root)
    (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : Low.Domain) (before : StateG Root source KemSK × WordState)
    (result : Low.Range query × (StateG Root source KemSK × WordState))
    (supported : result ∈ support ((stack (lowG lastOf currentScope) word query).run before)) :
    result.2.1.history.observations = before.1.history.observations := by
  rcases before with ⟨client, privateState⟩
  simp only [stack_apply, support_map] at supported
  change result ∈ (fun z => (z.1.1, (z.1.2, z.2))) '' support
    ((word .view).run privateState >>= fun view =>
      (word (.low view.1.parsed query)).run view.2 >>= fun low =>
        pure ((low.1.1, afterLowG lastOf currentScope query low.1.1 low.1.2 view.1 client), low.2)) at supported
  rcases supported with ⟨actual, first, rfl⟩
  simp only [mem_support_bind_iff, mem_support_pure_iff] at first
  rcases first with ⟨view, _viewSupport, low, _lowSupport, rfl⟩
  rfl
/-- Any original low program preserves the observation list, whatever Word replies it receives. -/
theorem low_program_observations {Value : Type}
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT WordState ProbComp))
    (lastOf : ObsT → Option Root)
    (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp Low Value) (before : StateG Root source KemSK × WordState)
    (result : Value × (StateG Root source KemSK × WordState))
    (supported : result ∈ support ((simulateQ (stack (lowG lastOf currentScope) word) work).run before)) :
    result.2.1.history.observations = before.1.history.observations := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query (stack (lowG lastOf currentScope) word)
    (fun state => state.1.history.observations = before.1.history.observations)
    (fun query state same reached first =>
      (low_observations word lastOf currentScope query state reached first).trans same)
    work before rfl result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.low_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.low_observations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.low_program_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.low_program_observations
