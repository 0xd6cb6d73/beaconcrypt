-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The actual public-frontend record route selects an opaque kernel, while source restoration remains private. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveFsCellKernel (Kernel nativeKernel)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld (World)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage (native nativeServer)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner Secret)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes (route)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads (Kind request)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads (reply actual)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK : Type}

def selected : RecordOwner → World n → Option Kernel
  | .serverPeer keyId, before => before.server.bind fun server => (server.records.server.peers keyId).map (·.kernel)
  | .beacon owner, before => (before.owners[owner]?).bind fun phase => match phase with
      | .inactive _ => none
      | .established _ current => some current

def kernel (frontend : RegistrationNativePublicFrontend.State source) (before : World n) (owner : RecordOwner) : Option Kernel :=
  (route frontend owner).bind fun internal => selected internal before

/-- The actual assigned owner, including missing and inactive cases, selects the interpreted opaque kernel. -/
theorem selected_source (crypto : FixedHkdfSha512NoSaltSource) (start : RootOutput) (cells : List FullOutput)
    (owner : RecordOwner) (before : World n) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.currentKernel owner
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase (native (nativeKernel crypto start cells) before)) =
      (selected owner before).map (nativeKernel crypto start cells) := by
  cases owner with
  | serverPeer keyId =>
    cases found : before.server with
    | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.currentKernel,
        selected, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase, native, found]
    | some server =>
      cases peer : server.records.server.peers keyId <;>
        simp [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.currentKernel,
          selected, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase, native, nativeServer,
          RawCtxGenericRoleStorage.nativeServer, found, peer]
  | beacon owner =>
    cases found : before.owners[owner]? with
    | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.currentKernel,
        selected, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase, native, found]
    | some phase => cases phase <;>
        simp [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.currentKernel,
          selected, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase, native,
          RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.nativePhase, found]

/-- Public handles use the same actual frontend route and retain every internal-owner alias. -/
theorem kernel_source (crypto : FixedHkdfSha512NoSaltSource) (start : RootOutput) (cells : List FullOutput)
    (frontend : RegistrationNativePublicFrontend.State source) (before : World n) (owner : RecordOwner) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.nativeKernel frontend
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase (native (nativeKernel crypto start cells) before)) owner =
      (kernel frontend before owner).map (nativeKernel crypto start cells) := by
  cases found : route frontend owner with
  | none => simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.nativeKernel,
      kernel, found, Option.bind_none, Option.map_none]
  | some internal =>
    simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.nativeKernel,
      kernel, found, Option.bind_some] using selected_source crypto start cells internal before

/-- The actual source restoration is a proof-side interpreter, not an argument to the executable read. -/
theorem restored_kernel (privateRoots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (backend : RegistrationNativePublicInterpreter.State n KemSK)
    (crypto : FixedHkdfSha512NoSaltSource) (start : RootOutput) (cells : List FullOutput) (before : World n) (owner : RecordOwner) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel owner
      (RegistrationNativePublicSourceState.restore privateRoots scalar frontend { backend with world := native (nativeKernel crypto start cells) before }) =
      (kernel frontend before owner).map (nativeKernel crypto start cells) :=
  (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.restored_kernel privateRoots scalar frontend
    { backend with world := native (nativeKernel crypto start cells) before } owner).trans (kernel_source crypto start cells frontend before owner)

/-- The interpreted opaque reply is the same actual optional current-chain or skipped-material read. -/
theorem read_source (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (privateRoots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (backend : RegistrationNativePublicInterpreter.State n KemSK)
    (crypto : FixedHkdfSha512NoSaltSource) (start : RootOutput) (cells : List FullOutput) (before : World n) (owner : RecordOwner) (kind : Kind) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential (request owner kind)
      (RegistrationNativePublicSourceState.restore privateRoots scalar frontend { backend with world := native (nativeKernel crypto start cells) before }) =
      actual crypto start cells (reply kind (kernel frontend before owner)) := by
  cases kind with
  | sendChain =>
    simp only [request, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read, restored_kernel]
    cases found : kernel frontend before owner <;> rfl
  | receiveChain =>
    simp only [request, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read, restored_kernel]
    cases found : kernel frontend before owner <;> rfl
  | skipped sequence =>
    simp only [request, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read, restored_kernel]
    cases found : kernel frontend before owner with
    | none => rfl
    | some current =>
      simp only [Option.map_some, Option.bind_some, RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.skipped_source]
      cases selected : RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.skipped current sequence <;>
        simp only [reply, selected, actual]

/-- The root-free live read emitter in world zero returns the literal original source reply. -/
theorem read_production (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (privateRoots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (backend : RegistrationNativePublicInterpreter.State n KemSK)
    (crypto : FixedHkdfSha512NoSaltSource) (start : RootOutput) (before : World n) (owner : RecordOwner) (kind : Kind) :
    simulateQ (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.lineageImpl crypto start [] 0)
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.emit (reply kind (kernel frontend before owner))) =
      pure (some (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential (request owner kind)
        (RegistrationNativePublicSourceState.restore privateRoots scalar frontend { backend with world := native (nativeKernel crypto start []) before }))) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.emit_production]
  rw [read_source]

#guard_full_output_values kernel_source includes [selected_source]
#guard_full_output_values restored_kernel includes [kernel_source, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.restored_kernel]
#guard_full_output_values read_source includes [restored_kernel, RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.skipped_source]
#guard_full_output_values read_production includes [read_source, RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.emit_production]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads.selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads.selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads.kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads.kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads.selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads.selected_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads.kernel_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads.kernel_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads.restored_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads.restored_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads.read_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads.read_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads.read_production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads.read_production
