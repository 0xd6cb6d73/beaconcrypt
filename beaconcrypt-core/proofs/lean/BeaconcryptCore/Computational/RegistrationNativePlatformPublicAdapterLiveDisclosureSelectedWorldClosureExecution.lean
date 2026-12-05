-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure
import BeaconcryptCore.Computational.RegistrationAgreementOptionState
/-! Saving and interpreting the complete ongoing opaque World/frontend client is exactly its adaptive stateful component interpretation. The selected key occurs only at this mathematical interpretation boundary. Complete optional results, all stopped local state and all component histories are retained; no normality, losslessness, source-execution equation or nonstopping premise is used. This computational reassociation alone is not the cryptographic comparison to the original physical profile. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosureExecution
open PqxdhServerAuthExperiment (Setup)
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure (State handler client)
open AdaptiveCtxDynamicKnownKeys
variable {n : Nat} {I KemSK ProviderState A : Type} {base : OracleSpec I}

noncomputable def source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxRomAuth.CtxNonce)
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (real : Bool) (decode : AdaptiveCtxReceive.RawDecoder) (key : RootOutput) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK)
      (OptionT (StateT (State n KemSK ProviderState × SourceState) ProbComp)) :=
  RegistrationAgreementOptionState.lower (sourceImpl real decode setup.source.crypto key)
    (handler setup wire sign seed scalar candidate provider nonces prior parent target nonce next route read)

/-- The exact same one-query component tree retains the complete optional reply, local backend/World and full component histories even when stopping. -/
theorem query (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxRomAuth.CtxNonce)
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (real : Bool) (decode : AdaptiveCtxReceive.RawDecoder) (key : RootOutput)
    (request : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Domain)
    (before : State n KemSK ProviderState) (component : SourceState) :
    ((source setup wire sign seed scalar candidate provider nonces prior parent target nonce next route read real decode key request).run).run
      (before, component) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (sourceImpl real decode setup.source.crypto key)
          (((handler setup wire sign seed scalar candidate provider nonces prior parent target nonce next route read request).run).run before)).run component := rfl

/-- The whole original adaptive free frontend has precisely its saved-client interpretation, with no successful-run or nonstopping condition and no selected key supplied to the executable client. -/
theorem interpretation (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxRomAuth.CtxNonce)
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (real : Bool) (decode : AdaptiveCtxReceive.RawDecoder) (key : RootOutput)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) A)
    (before : State n KemSK ProviderState) (component : SourceState) :
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (sourceImpl real decode setup.source.crypto key)
        (client setup wire sign seed scalar candidate provider nonces prior parent target nonce next route read work before)).run component =
      ((simulateQ (source setup wire sign seed scalar candidate provider nonces prior parent target nonce next route read real decode key) work).run).run
        (before, component) :=
  RegistrationAgreementOptionState.program (sourceImpl real decode setup.source.crypto key)
    (handler setup wire sign seed scalar candidate provider nonces prior parent target nonce next route read) work before component

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosureExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosureExecution.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosureExecution.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosureExecution.interpretation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosureExecution.interpretation
