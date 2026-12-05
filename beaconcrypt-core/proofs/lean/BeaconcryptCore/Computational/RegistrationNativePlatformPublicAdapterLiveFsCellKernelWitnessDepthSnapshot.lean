-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot
/-! The first-test snapshot's depth is the actual routed symbolic World counter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepthSnapshot
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget (recordOwner)
open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore (clientKernel)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth (depth)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK : Type}

/-- Projecting a native opening removes its unrelated KEM pool but preserves the chosen record kernel. -/
theorem projected_kernel (scope : Scope) (native : RegistrationNativeExperiment.State n KemSK source)
    (origin : Option RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.RootInfo) :
    clientKernel ⟨scope, RegistrationNativeKemServerState.project native, origin⟩ =
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (recordOwner scope.handle) native := by
  unfold clientKernel
  cases scope.handle <;> rfl

/-- An actual restored opening gives the key-free snapshot exactly the live symbolic send depth. -/
theorem depth_at_snapshot (scope : Scope) (privateRoots : RegistrationServerReferenceRestore.Roots)
    (scalar : PqxdhJointGapDh.ScalarBytes) (frontend : RegistrationNativePublicFrontend.State source)
    (backend : RegistrationNativePublicInterpreter.State n KemSK)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start key : PqxdhSecretInputKdf.RootOutput) (cells : List PqxdhFullSecretInputKdf.FullOutput)
    (before : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.State RegistrationNativePlatformPublicAdapterLiveFsCtxCell.Kernel)
    (origin : Option RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.RootInfo) :
    (clientKernel ⟨scope, RegistrationNativeKemServerState.project
      (RegistrationNativePublicSourceState.restore privateRoots scalar frontend
        {backend with world := (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native (n := n)
          (RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.native crypto start key cells) before)}), origin⟩).map
      (fun current => current.refined.control.send_sequence.val) = depth frontend before (recordOwner scope.handle) := by
  rw [projected_kernel]
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth.restored_depth privateRoots scalar frontend backend crypto start key cells before _

#guard_full_output_values depth_at_snapshot includes [projected_kernel, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth.restored_depth]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepthSnapshot


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepthSnapshot.projected_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepthSnapshot.projected_kernel


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepthSnapshot.depth_at_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepthSnapshot.depth_at_snapshot
