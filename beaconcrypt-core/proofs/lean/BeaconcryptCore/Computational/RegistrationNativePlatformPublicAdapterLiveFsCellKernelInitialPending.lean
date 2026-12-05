-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule
import BeaconcryptCore.Computational.RegistrationSeedPublic
/-! The real first-record AEAD capability can be assembled from public initial fields, message material and an opaque kernel. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPending
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveFsCellKernel (Kernel nativeKernel)
open RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate (Pending native)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule (project)
open RegistrationPublicationKernelErasure (mapOk)

private def dummy : PqxdhRecordLiftSeed.Seed := (RegistrationBoundKeySchedule.zero, RegistrationBoundKeySchedule.zero)

/-- The dummy seed supplies only a construction witness for the public capability fields; no actual chain or root is an input. -/
noncomputable def template (initial : RegistrationBoundKeySchedule.PublicInitial) (material : PqxdhDeploymentHiddenLayout.Material) : registration.ServerRecordAead :=
  (RegistrationBoundKeySchedule.factored_kernel initial material dummy).choose

/-- The executable capability retains the opaque kernel and the actual message material, with no concrete selected-chain bytes. -/
noncomputable def pending (initial : RegistrationBoundKeySchedule.PublicInitial) (material : PqxdhDeploymentHiddenLayout.Material)
    (kernel : Kernel) : Pending Kernel :=
  project (fun _ => kernel) (template initial material)

/-- The real two native KDF resumes produce exactly the restored capability whenever this opaque kernel interprets to their actual post-first-record kernel. -/
theorem pending_source (initial : RegistrationBoundKeySchedule.PublicInitial) (material : PqxdhDeploymentHiddenLayout.Material)
    (seed : PqxdhRecordLiftSeed.Seed) (source : FixedHkdfSha512NoSaltSource) (target : RootOutput) (cells : List FullOutput)
    (kernel : Kernel) (kernelRun : PqxdhRecordLiftSeed.serverKernel seed = .ok (nativeKernel source target cells kernel)) :
    RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial)
      (RawCtxSelectedInitialConstructor.response64 (RegistrationBoundKeySchedule.zero ++ seed.2))
      (RawCtxKdfRequestTable.fullResponse (PqxdhDeploymentHiddenLayout.joinOutput material seed).1) =
    .ok (.Ok (native (nativeKernel source target cells) (pending initial material kernel))) := by
  have templateEq := (RegistrationBoundKeySchedule.factored_kernel initial material dummy).choose_spec.1
  have mapped := RegistrationSeedPublic.selected_map (RegistrationBoundKeySchedule.restore initial)
    (PqxdhRootTableInitialization.rootArray RegistrationBoundKeySchedule.zero) rfl material dummy seed
    (nativeKernel source target cells kernel) kernelRun
  rw [templateEq] at mapped
  simpa only [RawCtxMaterialInterpretation.rust_map_ok, mapOk, pending, project, native,
    RegistrationKernelErasure.selected, template] using mapped

#guard_full_output_values pending_source includes [RegistrationSeedPublic.selected_map, RegistrationBoundKeySchedule.factored_kernel]
#guard_full_output_values pending includes [template, project]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPending.template' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPending.template

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPending.pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPending.pending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPending.pending_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPending.pending_source
