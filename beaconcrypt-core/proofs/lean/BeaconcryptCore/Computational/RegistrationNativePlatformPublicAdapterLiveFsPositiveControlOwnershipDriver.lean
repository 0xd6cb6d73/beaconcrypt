-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlOwnershipRoot
/-! Every actual Server root-reference query preserves the full current frontend image through its original ordinary or root path. The existing adaptive state-invariant theorem lifts these internally closed query facts over any unchanged driver program and any cell interpretation, retaining all observations and complete reached states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (exposed : Bool) (index : Nat)

/-- Every actual observed Server driver query preserves all frontend ownership fields, including the original root journal/mask branch. -/
theorem server_driver_image (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index query).run before)) :
    frontendImage result.2.2 = frontendImage before.2 := by
  cases query with
  | inl rootQuery =>
    rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_driver_root_run cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected
      cfg.pairs cfg.publicKey cfg.challenge exposed index rootQuery before] at supported
    exact (root_program_image cfg.setup.hmac index rootQuery _ result supported).trans (image_mask before.2)
  | inr oldQuery =>
    exact observed_lift_image _ before result
      (fun actual member => server_old_image cfg exposed oldQuery before.2 actual member) supported

/-- Every unchanged actual adaptive Server driver program preserves the full frontend image internally. -/
theorem server_driver_program_image {Value : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Value × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((simulateQ (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index) work).run before)) :
    frontendImage result.2.2 = frontendImage before.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query
    (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index)
    (fun state => frontendImage state.2 = frontendImage before.2)
    (fun query state prior actual member => (server_driver_image cfg exposed index query state actual member).trans prior)
    work before rfl result supported

/-- Arbitrary interpretation of the same complete actual driver run preserves its actual frontend image without a source or World invariant. -/
theorem server_driver_interpreted_image {Value : Type}
    (impl : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + unifSpec) ProbComp)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Value × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ impl
      ((simulateQ (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge exposed index) work).run before))) :
    frontendImage result.2.2 = frontendImage before.2 :=
  server_driver_program_image cfg exposed index work before result
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_driver_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_driver_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_driver_program_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_driver_program_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_driver_interpreted_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_driver_interpreted_image
