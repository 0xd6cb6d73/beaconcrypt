-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlEntrySupport
/-! Actual ordinary Server agreement leaves and their original pre-call journal retain the complete frontend ownership image. Every backend and private KEM branch closes its frame internally while retaining its actual reached native/provider state; no whole-driver frame or state-reset premise is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
/-- The exact actual request journal and original masks preserve all frontend ownership coordinates. -/
theorem server_request_image (request : RegistrationAgreementExecutor.Request)
    (before : StateH n source P KemSK) (result : Unit × StateH n source P KemSK)
    (supported : result ∈ support ((serverRequestH request).run before)) :
    frontendImage result.2 = frontendImage before := by
  rw [server_journal_run] at supported
  have same := OracleComp.eq_of_mem_support_pure _ supported
  exact (congrArg (fun point => frontendImage point.2) same).trans rfl

variable [AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (exposed : Bool)

/-- Every actual Server kernel leaf preserves the full frontend image through its own original backend/provider effects. -/
theorem server_kernel_image (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((serverKernelH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed query).run before)) :
    frontendImage result.2 = frontendImage before := by
  cases query with
  | inl request =>
    cases request with
    | inl primitive => exact primitive_image cfg.setup cfg.checks cfg.representation cfg.created.seed primitive before result supported
    | inr kem => exact kem_image cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed (.inr kem) before result supported
  | inr request => exact congrArg (fun point => frontendImage point.2) (OracleComp.eq_of_mem_support_pure _ supported)

/-- Every actual ordinary Server agreement call preserves the full frontend image after its original journal boundary. -/
theorem server_old_image (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((serverOldH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed query).run before)) :
    frontendImage result.2 = frontendImage before := by
  simp only [serverOldH, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, member, finished⟩ := supported
  have priorImage := server_request_image query.1 before actual member
  have suffix := simulate_image
    (serverKernelH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed)
    (fun request state after supported => server_kernel_image cfg exposed request state after supported)
    _ actual.2 result finished
  exact suffix.trans priorImage

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_request_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_request_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_kernel_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_kernel_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_old_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_old_image
