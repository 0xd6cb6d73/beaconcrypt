-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes
import BeaconcryptCore.Computational.RegistrationNativePublicSourceState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields
/-! Public Beacon handles are resolved through the literal frontend worldOwner field before reading opaque record slots. Source public indices, internal World indices, session handles and authentication ordinals are never identified. Missing handles and duplicate routes retain their exact behavior under native restoration. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes
open PqxdhSecretInputKdf (RootOutput)
variable {source : RegistrationNativeMldsa.Source} {n : Nat} {KemSK : Type}

def route (frontend : RegistrationNativePublicFrontend.State source) : RecordOwner → Option RecordOwner
  | .serverPeer keyId => some (.serverPeer keyId)
  | .beacon index => (frontend.beacons[index]?).map fun owner => .beacon owner.view.worldOwner

def nativeRoute (before : RegistrationNativeExperiment.State n KemSK source) : RecordOwner → Option RecordOwner
  | .serverPeer keyId => some (.serverPeer keyId)
  | .beacon index => (before.beacons[index]?).map fun owner => .beacon owner.worldOwner

def kernel (frontend : RegistrationNativePublicFrontend.State source) (before : State n) (owner : RecordOwner) :
    Option Kernel := (route frontend owner).bind fun internal => selectedKernel internal before

def nativeKernel (frontend : RegistrationNativePublicFrontend.State source)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n) (owner : RecordOwner) :
    Option ratchet.concrete.ConcreteRatchetKernel := (route frontend owner).bind fun internal => currentKernel internal before

/-- Public routing chooses the literal stored World handle even when it differs from the public source index; every missing handle remains missing. -/
theorem beacon_route (frontend : RegistrationNativePublicFrontend.State source) (index : Nat) :
    route frontend (.beacon index) = (frontend.beacons[index]?).map (fun owner => .beacon owner.view.worldOwner) := rfl

/-- Native private root/scalar restoration preserves every public-to-World route without handle equality, identity injectivity or root/kernel premises. -/
theorem restored_route (privateRoots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (backend : RegistrationNativePublicInterpreter.State n KemSK)
    (owner : RecordOwner) :
    nativeRoute (RegistrationNativePublicSourceState.restore privateRoots scalar frontend backend) owner = route frontend owner := by
  cases owner with
  | serverPeer keyId => rfl
  | beacon index =>
    simp only [nativeRoute, route, RegistrationNativePublicSourceState.restore,
      RegistrationNativePublicSourceState.owners, List.getElem?_map, Option.map_map]
    congr 1

/-- Literal native source restoration reaches the same actual World kernel through the public owner's stored World handle. No public/internal index equation or source-kernel premise is supplied. -/
theorem restored_kernel (privateRoots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (backend : RegistrationNativePublicInterpreter.State n KemSK)
    (owner : RecordOwner) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel owner
      (RegistrationNativePublicSourceState.restore privateRoots scalar frontend backend) =
      nativeKernel frontend (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase backend.world) owner := by
  cases owner with
  | serverPeer keyId =>
    change (backend.world.server.bind fun server => (server.records.server.peers keyId).map RawCtxServerRouting.Peer.kernel) =
      (currentKernel (.serverPeer keyId) (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase backend.world))
    cases stored : backend.world.server with
    | none => simp [currentKernel, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase, stored]
    | some server =>
      cases peer : server.records.server.peers keyId <;>
        simp [currentKernel, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase, stored, peer]
  | beacon index =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, nativeKernel, route,
      RegistrationNativePublicSourceState.restore, RegistrationNativePublicSourceState.owners,
      List.getElem?_map, Option.bind_map]
    cases found : frontend.beacons[index]? with
    | none => rfl
    | some selected =>
      change RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel
        backend.world.owners[selected.view.worldOwner]? =
        currentKernel (.beacon selected.view.worldOwner)
          (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase backend.world)
      cases stored : backend.world.owners[selected.view.worldOwner]? with
      | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel,
          currentKernel, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase, stored]
      | some phase => cases phase <;>
          simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel,
            currentKernel, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase, stored]



/-- Every actual selected public owner reaches the same complete record kernel after opaque interpretation, including aliases and inactive/missing World entries. -/
theorem kernel_native (key : RootOutput) (frontend : RegistrationNativePublicFrontend.State source)
    (before : State n) (owner : RecordOwner) :
    nativeKernel frontend (native key before) owner =
      (kernel frontend before owner).map (RawCtxSelectedMessageReveals.nativeKernel key) := by
  cases found : route frontend owner with
  | none => simp only [nativeKernel, kernel, found, Option.bind_none, Option.map_none]
  | some internal =>
    simpa only [nativeKernel, kernel, found, Option.bind_some] using selected_native key internal before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.beacon_route' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.beacon_route

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.restored_route' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.restored_route

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.restored_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.restored_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.kernel_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.kernel_native
