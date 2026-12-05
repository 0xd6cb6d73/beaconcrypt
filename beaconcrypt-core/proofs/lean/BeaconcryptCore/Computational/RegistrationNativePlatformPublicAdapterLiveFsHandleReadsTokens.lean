-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReadsPolicy
/-! Actual token storage restoration preserves optional root reads and their original pending input, including missing and consumed handles. -/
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

variable (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : RootOutput)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)

theorem token_root_source (before : NativeH n source P) (handle : Nat) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential (.tokenRoot handle)
      (RegistrationNativeKemServerState.toNative (renderNative crypto root before).1
        (PqxdhLiveKemBirth.empty : PqxdhLiveKemBirth.Pool KemSK)) =
      ((before.server.sessions[handle]?).join).map (fun ready =>
        .chain (CellService.realize crypto (CellService.ofRoot crypto root) (before.roots ready.reference))) := by
  cases found : before.server.sessions[handle]? with
  | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
      RegistrationNativeKemServerState.toNative, renderNative,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, found]
  | some entry => cases entry <;> simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
      RegistrationNativeKemServerState.toNative, renderNative,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native, found]

theorem token_input_source (before : NativeH n source P) (handle : Nat) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential (.tokenInput handle)
      (RegistrationNativeKemServerState.toNative (renderNative crypto root before).1
        (PqxdhLiveKemBirth.empty : PqxdhLiveKemBirth.Pool KemSK)) =
      ((before.server.sessions[handle]?).join).map (fun ready =>
        .rootInput ready.agreement.pending.root_key_input) := by
  cases found : before.server.sessions[handle]? with
  | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
      RegistrationNativeKemServerState.toNative, renderNative,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, found]
  | some entry => cases entry <;> simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
      RegistrationNativeKemServerState.toNative, renderNative,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native, found]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.token_root_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.token_root_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.token_input_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.token_input_source
