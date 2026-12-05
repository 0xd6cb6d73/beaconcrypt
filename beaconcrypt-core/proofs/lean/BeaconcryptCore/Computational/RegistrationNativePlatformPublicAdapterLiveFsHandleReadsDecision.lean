-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReadsTokens
/-! Every actual live read decision has its original source reply at stop zero, retaining policy refusal, optional fields and private KEM handle selection. -/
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

theorem decision_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : NativeH n source P) :
    simulateQ (CellService.worldZero crypto root)
      (readAfterPolicyH (KemSK := KemSK) created credential target transcript request before) =
      pure (readOf (KemSK := KemSK) created credential
        (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop created credential target)
        transcript request (renderNative crypto root before).1) := by
  by_cases refused : policyH target transcript before request
  · simp [readAfterPolicyH, readOf, policy_source, refused]
  · simp only [readAfterPolicyH, readOf, policy_source, refused, Bool.false_eq_true, ite_false]
    cases request with
    | identity entity => cases entity <;> rfl
    | mldsa entity => cases entity <;> rfl
    | beacon index field => cases field <;> rfl
    | tokenRoot handle =>
      simp only [token_root_source]
      cases found : (before.server.sessions[handle]?).join <;>
        simp [emit_zero]
    | tokenInput handle => simp only [token_input_source]; rfl
    | sendChain owner =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read, kernel_source]
      cases found : kernelH owner before <;>
        simp [emit_zero, renderKernel, RawCtxChainInterpretation.mapChains]
    | receiveChain owner =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read, kernel_source]
      cases found : kernelH owner before <;>
        simp [emit_zero, renderKernel, RawCtxChainInterpretation.mapChains]
    | skipped owner sequence =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read, kernel_source]
      cases found : kernelH owner before with
      | none => simp
      | some current =>
        simp only [Option.map_some, Option.bind_some, skipped_source]
        cases skippedH current sequence <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.decision_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.decision_source
