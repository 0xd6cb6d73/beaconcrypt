-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlOwnershipServer
/-! The actual root leaf and observed root program preserve the full Server frontend while retaining their genuine root-map, cache, permanent receipt and per-call observation effects. This is structural field preservation for every literal/atom/refused outcome, with no root-value, source, invariant or successful-completion premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Every actual root leaf outcome preserves all Server frontend ownership coordinates. -/
theorem root_leaf_image (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : StateH n source P KemSK) (result : Option Handle × StateH n source P KemSK)
    (supported : result ∈ support ((rootLeafH hmac index request word).run before)) :
    frontendImage result.2 = frontendImage before := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_admitted hmac index request word before admitted] at supported
    obtain ⟨actual, _member, same⟩ := OracleComp.mem_support_map_peel _ _ supported
    exact (congrArg (fun point => frontendImage point.2) same).trans rfl
  · rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_refused hmac index request word before admitted] at supported
    have same := OracleComp.eq_of_mem_support_pure _ supported
    exact (congrArg (fun point => frontendImage point.2) same).trans rfl

/-- Actual root presence and its original Fixed observation append retain the leaf's complete frontend image. -/
theorem root_program_image (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Bool × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((rootProgramH hmac index query).run before)) :
    frontendImage result.2.2 = frontendImage before.2 := by
  simp only [rootProgramH, StateT.run, mem_support_bind_iff] at supported
  obtain ⟨actual, member, finished⟩ := supported
  have priorImage := root_leaf_image hmac index _ query.2 before.2 actual member
  have same := OracleComp.eq_of_mem_support_pure _ finished
  exact (congrArg (fun point => frontendImage point.2.2) same).trans priorImage

/-- Lifting actual H work retains its complete reached frontend and the original observation carrier. -/
theorem observed_lift_image {Value : Type}
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Value × (List (Option Handle) × StateH n source P KemSK))
    (frame : ∀ actual ∈ support (work.run before.2), frontendImage actual.2 = frontendImage before.2)
    (supported : result ∈ support ((liftObservedH work).run before)) :
    frontendImage result.2.2 = frontendImage before.2 := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run work before] at supported
  obtain ⟨actual, member, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact (congrArg (fun point => frontendImage point.2.2) same).trans (frame actual member)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_leaf_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_leaf_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_program_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_program_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_lift_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_lift_image
