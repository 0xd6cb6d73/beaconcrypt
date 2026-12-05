-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenanceObserver
/-! The initial pre-view wrapper retains the exact low-query result while the accepted observer extends source origins over its actual receipt suffix. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (Runtime StateH CellSpec cells wordH viewH)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT lastOf)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (TagState)
open RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs (RootCache)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack Layer)
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
  (source := source) (KemSK := KemSK)

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

/-- Forgetting only the pre-call view gives the same complete interpreted low result. -/
theorem initial_lowView_forget (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : Low.Domain) (before : ClientStateO n source P KemSK) :
    Prod.map Prod.fst id <$> (stack (A := fun q : Low.Domain => Low.Range q × View RootO)
      (lowViewG lastO scope) (wordO cfg index target) query).run before =
      (stack (lowG lastO scope) (wordO cfg index target) query).run before := by
  rcases before with ⟨client, state⟩
  erw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply,
    RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  rw [← lowG_lowViewG lastO scope query client, simulateQ_map, StateT.run_map,
    Functor.map_map, Functor.map_map]
  rfl

/-- The SAME complete low-view result inherits the accepted joint invariant. -/
theorem initial_joint_lowView_inv (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : Low.Domain) (before : ClientStateO n source P KemSK)
    (prior : JointInvO cfg.setup.hmac index before)
    (result : (Low.Range query × View RootO) × ClientStateO n source P KemSK)
    (supported : result ∈ support ((stack (A := fun q : Low.Domain => Low.Range q × View RootO)
      (lowViewG lastO scope) (wordO cfg index target) query).run before)) :
    JointInvO cfg.setup.hmac index result.2 := by
  apply joint_low_inv cfg index target scope query before prior (result.1.1, result.2)
  rw [← initial_lowView_forget cfg index target scope query before, support_map]
  exact ⟨result, supported, rfl⟩

/-- Every token of the captured pre-call view keeps its origin in this SAME reached receipt log. -/
theorem initial_lowView_token_origin (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : Low.Domain) (before : ClientStateO n source P KemSK)
    (prior : WordInvO cfg.setup.hmac index before.2)
    (result : (Low.Range query × View RootO) × ClientStateO n source P KemSK)
    (supported : result ∈ support ((stack (A := fun q : Low.Domain => Low.Range q × View RootO)
      (lowViewG lastO scope) (wordO cfg index target) query).run before))
    (token : Nat) (value : RootO) (found : result.1.2.tokens token = some value) :
    Origin index (labelsH result.2.2.1.1.2.2) value := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply, support_map] at supported
  obtain ⟨actual, actualRun, rfl⟩ := supported
  obtain ⟨future, grows⟩ := wordO_program_grow cfg index target
    ((lowViewG lastO scope query).run before.1) before.2 prior actual actualRun
  change actual ∈ support ((wordO cfg index target .view).run before.2 >>= fun view =>
    (wordO cfg index target (.low view.1.parsed query)).run view.2 >>= fun low =>
      pure (((low.1.1, view.1), afterLowG lastO scope query low.1.1 low.1.2 view.1 before.1), low.2)) at actualRun
  rw [wordO_view_run] at actualRun
  obtain ⟨view, viewRun, continuation⟩ := mem_support_bind_peel _ _ actualRun
  have viewEq : view = (tagViewH before.2.2 (viewH (maskWordO before.2).1.1.1), maskWordO before.2) := by
    exact OracleComp.eq_of_mem_support_pure _ viewRun
  subst view
  obtain ⟨low, lowRun, finished⟩ := mem_support_bind_peel _ _ continuation
  have eq : actual = (((low.1.1, tagViewH before.2.2 (viewH (maskWordO before.2).1.1.1)),
      afterLowG lastO scope query low.1.1 low.1.2
        (tagViewH before.2.2 (viewH (maskWordO before.2).1.1.1)) before.1), low.2) := by
    exact OracleComp.eq_of_mem_support_pure _ finished
  subst actual
  have origin := viewH_token_origin cfg.setup.hmac index (maskWordO before.2).1 before.2.2
    (maskWordO_inv cfg.setup.hmac index before.2 prior) token value found
  change Origin index (labelsH before.2.1.1.2.2) value at origin
  change low.2.1.1.2.2 = before.2.1.1.2.2 ++ future at grows
  rw [grows]
  simpa only [labelsH, List.filterMap_append] using
    origin_append index _ (labelsH future) value origin

#guard_full_output_values initial_lowView_forget includes [lowG_lowViewG]
#guard_full_output_values initial_joint_lowView_inv includes [joint_low_inv, initial_lowView_forget]
#guard_full_output_values initial_lowView_token_origin includes [wordO_view_run, viewH_token_origin, wordO_program_grow, origin_append]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_lowView_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_lowView_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_joint_lowView_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_joint_lowView_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_lowView_token_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_lowView_token_origin
