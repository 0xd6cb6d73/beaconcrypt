-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell
/-! Route the tested live record to its symbolic kernel before observing the public send counter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic (State)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes (route)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {Kernel : Type}

/-- This is the actual owner route over the persistent symbolic World, including missing and inactive cases. -/
def selected : RecordOwner → State Kernel → Option Kernel
  | .serverPeer keyId, before => before.server.bind fun server => (server.records.server.peers keyId).map (·.kernel)
  | .beacon owner, before => (before.owners[owner]?).bind fun phase => match phase with
      | .inactive _ => none
      | .established _ current => some current

def kernel (frontend : RegistrationNativePublicFrontend.State source) (before : State Kernel) (owner : RecordOwner) : Option Kernel :=
  (route frontend owner).bind fun internal => selected internal before

/-- Every actual selected kernel, including absence, is restored by the world's private interpreter. -/
theorem selected_source (interpret : Kernel → ConcreteRatchetKernel) (owner : RecordOwner) (before : State Kernel) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.currentKernel owner
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native (n := n) interpret before)) =
      (selected owner before).map interpret := by
  cases owner with
  | serverPeer keyId =>
    cases found : before.server with
    | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.currentKernel, selected,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native,
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.privateState,
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native, found]
    | some server =>
      cases peer : server.records.server.peers keyId <;>
        simp [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.currentKernel, selected,
          RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native,
          RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.privateState,
          RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native,
          RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.nativeServer,
          RawCtxGenericRoleStorage.nativeServer, found, peer]
  | beacon owner =>
    cases found : before.owners[owner]? with
    | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.currentKernel, selected,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native,
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.privateState,
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native, found]
    | some phase => cases phase <;>
      simp [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.currentKernel, selected,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native,
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.privateState,
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native,
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.nativePhase, found]

/-- Public routing preserves every owner alias; no selected-root equality is assumed. -/
theorem kernel_source (interpret : Kernel → ConcreteRatchetKernel) (frontend : RegistrationNativePublicFrontend.State source)
    (before : State Kernel) (owner : RecordOwner) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.nativeKernel frontend
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native (n := n) interpret before)) owner =
      (kernel frontend before owner).map interpret := by
  cases found : route frontend owner with
  | none => simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.nativeKernel,
      kernel, found, Option.bind_none, Option.map_none]
  | some internal =>
    simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.nativeKernel,
      kernel, found, Option.bind_some] using selected_source (n := n) interpret internal before

/-- Tested depth reads the actual public control counter without interpreting any chain or message key. -/
def depth (frontend : RegistrationNativePublicFrontend.State source)
    (before : State RegistrationNativePlatformPublicAdapterLiveFsCtxCell.Kernel) (owner : RecordOwner) : Option Nat :=
  (kernel frontend before owner).map (fun current => current.control.send_sequence.val)

/-- The opaque selected kernel and privately reconstructed native kernel expose exactly the same tested depth. -/
theorem depth_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start key : PqxdhSecretInputKdf.RootOutput) (cells : List PqxdhFullSecretInputKdf.FullOutput)
    (frontend : RegistrationNativePublicFrontend.State source)
    (before : State RegistrationNativePlatformPublicAdapterLiveFsCtxCell.Kernel) (owner : RecordOwner) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.nativeKernel frontend
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native (n := n)
          (RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.native crypto start key cells) before)) owner).map
      (fun current => current.refined.control.send_sequence.val) = depth frontend before owner := by
  rw [kernel_source]
  simp only [depth, Option.map_map]
  rfl

/-- The actual public source-state restoration uses that same routed symbolic kernel. -/
theorem restored_kernel {KemSK : Type} (privateRoots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (backend : RegistrationNativePublicInterpreter.State n KemSK)
    (interpret : Kernel → ConcreteRatchetKernel) (before : State Kernel) (owner : RecordOwner) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel owner
      (RegistrationNativePublicSourceState.restore privateRoots scalar frontend
        {backend with world := RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native (n := n) interpret before}) =
      (kernel frontend before owner).map interpret :=
  (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.restored_kernel privateRoots scalar frontend
    {backend with world := RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native (n := n) interpret before} owner).trans
      (kernel_source (n := n) interpret frontend before owner)

/-- The actual restored public source state exposes the same control depth as the opaque World. -/
theorem restored_depth {KemSK : Type} (privateRoots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (backend : RegistrationNativePublicInterpreter.State n KemSK)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start key : PqxdhSecretInputKdf.RootOutput) (cells : List PqxdhFullSecretInputKdf.FullOutput)
    (before : State RegistrationNativePlatformPublicAdapterLiveFsCtxCell.Kernel) (owner : RecordOwner) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel owner
      (RegistrationNativePublicSourceState.restore privateRoots scalar frontend
        {backend with world := (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native (n := n) (RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.native crypto start key cells) before)})).map
      (fun current => current.refined.control.send_sequence.val) = depth frontend before owner := by
  rw [restored_kernel]
  simp only [depth, Option.map_map]
  rfl

#guard_full_output_values restored_depth includes [restored_kernel]

#guard_full_output_values restored_kernel includes [kernel_source, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.restored_kernel]

#guard_full_output_values depth_source includes [kernel_source]
#guard_full_output_values depth excludes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.native, RawCtxSelectedMessageKey.interpret]

#guard_full_output_values kernel_source includes [selected_source]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth.selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth.selected


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth.kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth.kernel


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth.selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth.selected_source


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth.kernel_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth.kernel_source


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth.depth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth.depth


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth.depth_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth.depth_source


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth.restored_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth.restored_kernel


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth.restored_depth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth.restored_depth
