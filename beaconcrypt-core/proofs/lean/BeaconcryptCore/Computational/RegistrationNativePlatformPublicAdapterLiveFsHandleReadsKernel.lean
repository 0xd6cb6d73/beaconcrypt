-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReadsEmit
/-! Source current-kernel selection preserves the actual public-to-physical owner route under directional chain interpretation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

theorem kernel_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (before : NativeH n source P) (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel owner
      (RegistrationNativeKemServerState.toNative (renderNative crypto root before).1
        (PqxdhLiveKemBirth.empty : PqxdhLiveKemBirth.Pool KemSK)) =
      (kernelH owner before).map (renderKernel crypto root) := by
  cases owner with
  | serverPeer identifier =>
    cases found : before.server.world.world.server <;>
      simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel,
        kernelH, renderNative, RegistrationNativeKemServerState.toNative,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, renderEnvironment,
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native, found,
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.nativeServer,
        RawCtxGenericRoleStorage.nativeServer, Function.comp_def]
  | beacon index =>
    cases found : before.beacons[index]? with
    | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel,
        kernelH, renderNative, RegistrationNativeKemServerState.toNative,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, renderEnvironment,
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native, found]
    | some beacon =>
      cases located : before.server.world.world.owners[beacon.worldOwner]? with
      | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel,
        kernelH, renderNative, RegistrationNativeKemServerState.toNative,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, renderEnvironment,
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native, found, located,
          RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel]
      | some phase => cases phase <;> simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel,
        kernelH, renderNative, RegistrationNativeKemServerState.toNative,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, renderEnvironment,
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native, found, located,
          RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel,
          RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.nativePhase]

theorem skipped_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (current : KernelH) (sequence : U64) :
    RawCtxProtocolReveals.skippedKey (renderKernel crypto root current) sequence = skippedH current sequence :=
  RustM.ok.inj ((RawCtxProtocolReveals.skipped_exact (renderKernel crypto root current) sequence).symm.trans
    ((RawCtxChainInterpretation.receive_key_chains _ _ current sequence).trans
      (refined_receive_key_total current sequence).choose_spec))


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.kernel_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.kernel_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.skipped_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.skipped_source
