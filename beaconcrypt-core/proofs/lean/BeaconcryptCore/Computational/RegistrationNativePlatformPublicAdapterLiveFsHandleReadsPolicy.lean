-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReadsKernel
/-! The live read policy keeps the original transcript decision, actual KEM phase and optional one-use token presence under private interpretation. -/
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

theorem policy_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (before : NativeH n source P) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) :
    RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop created credential target
      transcript (renderNative crypto root before).1 request = policyH target transcript before request := by
  cases request with
  | beacon index field => cases field <;> rfl
  | tokenRoot handle | tokenInput handle =>
    cases found : before.server.sessions[handle]? with
    | none => simp [policyH, RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop,
          RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
          renderNative, RegistrationNativeKemServerState.toNative,
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, found]
    | some entry => cases entry <;> simp [policyH, RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop,
          RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
          renderNative, RegistrationNativeKemServerState.toNative,
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, found]
  | _ => rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.policy_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.policy_source
