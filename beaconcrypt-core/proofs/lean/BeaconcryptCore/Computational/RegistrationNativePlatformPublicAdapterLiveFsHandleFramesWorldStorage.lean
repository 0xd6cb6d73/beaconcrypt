-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesWorldResolve
/-! Exact Server peer updates and Beacon readiness commute with the complete native World projection. Public owner positions and associated metadata remain their original values. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhRecordLiftInterface
open PqxdhSecretInputKdf (RootOutput)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage (native nativeServer)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon (nativePhase)
variable {n : Nat}

theorem server_update_source (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (saved : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Server KernelH)
    (keyId : U64) (binding : PeerBinding) (kernel : KernelH) :
    nativeServer (renderKernel crypto root)
      { saved with records := { saved.records with server := { saved.records.server with
        peers := Function.update saved.records.server.peers keyId
          (some ⟨binding.identity, kernel, binding.associatedArray saved.records.server.identity⟩) } } } =
      let original := nativeServer (renderKernel crypto root) saved
      { original with records := { original.records with server := { original.records.server with
        peers := Function.update original.records.server.peers keyId
          (some ⟨binding.identity, renderKernel crypto root kernel,
            binding.associatedArray original.records.server.identity⟩) } } } := by
  dsimp only [nativeServer, RawCtxGenericRoleStorage.nativeServer]
  congr 4
  funext kid
  by_cases same : kid = keyId <;> simp [same]

theorem ready_source (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (before : WorldH n) (owner : Nat) :
    beaconReadyH before owner = decide (PqxdhRecordLiftWorld.BeaconReady (nativeWorld crypto root before) owner) := by
  cases found : before.owners[owner]? with
  | none => simp [beaconReadyH, PqxdhRecordLiftWorld.BeaconReady, nativeWorld, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native, found]
  | some phase =>
      cases phase with
      | inactive phase =>
          cases phase <;> simp [beaconReadyH, PqxdhRecordLiftWorld.BeaconReady, nativeWorld, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native, nativePhase, found]
      | established shell kernel =>
          simp [beaconReadyH, PqxdhRecordLiftWorld.BeaconReady, nativeWorld, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native, nativePhase, found]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.server_update_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.server_update_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.ready_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.ready_source
