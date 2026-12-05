-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalStageFold
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterSourceLogLift
/-! Folding callback observations retains exactly the earlier capture, the actual opening fields and the reached closing observation. Internal Stage events contribute no classical secret. Failure observations retain the actual terminal generator coordinate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCallbacks
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterSourceEvents (Event Spec Log State Outcome store outcome append callback)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive capture fields event)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P : Type} {source : RegistrationNativeMldsa.Source}

noncomputable def extended (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (query : Spec.Domain) (before : State n KemSK R P)
    (result : RustM (Spec.Range query × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R) ×
      (RegistrationNativePlatformSdkReification.Backend n KemSK × P)) : Archive :=
  capture view before.backend.2.2 ++
    fields view (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) ++
    event view (.closed query result.1 result.2)

theorem preserved (view : AdapterPublicWrapperState.MaterialView source KemSK) (query : Spec.Domain)
    (operation : State n KemSK R P → ProbComp (Outcome n KemSK R P (Spec.Range query)))
    (neutral : ∀ before result, result ∈ support (operation before) →
      capture view result.2.2.2 = capture view before.backend.2.2)
    (before : State n KemSK R P) (result : Outcome n KemSK R P (Spec.Range query))
    (supported : result ∈ support (callback query operation before)) :
    capture view result.2.2.2 = extended view query before (outcome result) := by
  simp only [callback, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨inner, reached, same⟩ := supported
  cases same
  rw [RegistrationNativePlatformPublicAdapterArchivalCapture.capture_append]
  rw [neutral _ inner reached]
  simp only [append, List.flatMap_append,
    capture, List.flatMap_cons, List.flatMap_nil, List.append_nil, event, extended,
    RegistrationNativePlatformPublicAdapterSourceEvents.backend, outcome, store]
  rfl

/-- Joint capture transport computes the closing observation from that same actual physical outcome. -/
theorem joint (view : AdapterPublicWrapperState.MaterialView source KemSK) (query : Spec.Domain)
    (operation : State n KemSK R P → ProbComp (Outcome n KemSK R P (Spec.Range query)))
    (neutral : ∀ before result, result ∈ support (operation before) →
      capture view result.2.2.2 = capture view before.backend.2.2)
    (before : State n KemSK R P) :
    (fun result => (outcome result, capture view result.2.2.2)) <$> callback query operation before =
    (fun result => (result, extended view query before result)) <$>
      (outcome <$> callback query operation before) := by
  rw [Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  apply OracleComp.bind_congr_of_forall_mem_support
  intro result supported
  change pure (outcome result, capture view result.2.2.2) =
    pure (outcome result, extended view query before (outcome result))
  rw [preserved view query operation neutral before result supported]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCallbacks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCallbacks.preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCallbacks.preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCallbacks.joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCallbacks.joint
