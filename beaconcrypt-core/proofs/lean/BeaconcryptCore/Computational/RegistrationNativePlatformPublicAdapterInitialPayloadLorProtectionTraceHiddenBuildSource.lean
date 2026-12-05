-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildEmbedding
/-! The full corrected Build body retains its actual selective-hidden execution and complete source World, with no successful-response condition. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildSource
open PqxdhServerAuthExperiment (Setup)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend (State native handler)
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I}
/-- Every actual material response, failure and full poststate of the source Build is preserved by the symbolic body. -/
theorem source {Platform E : Type} [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (reserve : StateT Platform ProbComp Bool) (handle : Nat) (application : Option (Slice U8))
    (server : RegistrationNativeSecretWordMessage.ServerState)
    (platform : RegistrationNativePlatformBoundCompiler.PublicState Platform) (before : State n KemSK) :
    (fun result => (((result.1.1.1, RegistrationNativeSecretWordMessage.ServerState.eval candidate result.1.1.2), result.1.2), native candidate result.2)) <$>
      (simulateQ (handler setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ
        (RegistrationNativeSecretWordInterface.liftLocal false ∘ₛ RegistrationNativePlatformSecretWordBuild.wordEmbedding))
        (((RegistrationNativePlatformSecretWordBuild.body setup.source view failure allocation erased helper sign writer reserve handle application).run server).run platform)).run before =
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (RegistrationNativeWire.ledgerCodec wire) route)
        ((simulateQ (RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
          (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate))
          (simulateQ (RegistrationNativePublicFrontend.liftLocal false ∘ₛ RegistrationNativePlatformSecretWordBuild.nativeEmbedding)
            ((simulateQ (RegistrationNativePlatformServerFrontendCompiler.target setup.source view failure allocation erased helper sign writer reserve)
              ((RegistrationNativePlatformServerFrontendProgram.program handle application).run (server.eval candidate))).run platform))).run (native candidate before).1)).run before.world := by
  have build := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildEmbedding.body_source
    setup wire route sign seed scalar candidate selected pairs publicKey challenge view failure allocation erased helper writer reserve handle application server platform before
  have evaluated := congrArg (Functor.map (Prod.map id (native candidate))) build
  have closed := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosingSource.source
    setup wire route sign seed scalar candidate selected pairs publicKey challenge
    (simulateQ (RegistrationNativePublicFrontend.liftLocal false ∘ₛ RegistrationNativePlatformSecretWordBuild.nativeEmbedding)
      ((simulateQ (RegistrationNativePlatformServerFrontendCompiler.target setup.source view failure allocation erased helper sign writer reserve)
        ((RegistrationNativePlatformServerFrontendProgram.program handle application).run (server.eval candidate))).run platform)) before
  simp only [QueryImpl.simulateQ_compose, Functor.map_map, Prod.map_def, id_eq] at evaluated closed ⊢
  exact evaluated.symm.trans closed
#guard_full_output_values source includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildEmbedding.body_source, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosingSource.source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildSource.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildSource.source
