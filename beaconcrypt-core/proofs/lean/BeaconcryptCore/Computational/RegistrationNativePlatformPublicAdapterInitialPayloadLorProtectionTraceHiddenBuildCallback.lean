-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordFrontendPrograms
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildEmbedding
/-! The complete corrected build callback executes the same dynamic source compiler and persistent platform state after symbolic one-use reference evaluation. Only the material address is evaluated; pin/reserve/seal/hash/serialization/install failures remain the literal source tree. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildCallback
open PqxdhServerAuthExperiment (Setup)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend (handler)
open PqxdhKemIndCca
open RegistrationNativePlatformSecretWordOrdinary (State evaluate)
variable {n : Nat} {I KemSK Platform E : Type} {base : OracleSpec I}
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before
private theorem physical {A : Type} (work : OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n) A) :
    simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed
      (simulateQ RegistrationNativePlatformPublicFrontend.embedLocal
        (simulateQ (RegistrationNativePlatformPublicFrontend.buildEmbedding (KemSK := KemSK)) work)) =
    simulateQ (RegistrationNativePublicFrontend.liftLocal false ∘ₛ RegistrationNativePlatformSecretWordBuild.nativeEmbedding) work := by
  rw [← QueryImpl.simulateQ_compose RegistrationNativePlatformPublicFrontend.embedLocal RegistrationNativePlatformPublicFrontend.buildEmbedding,
    ← QueryImpl.simulateQ_compose RegistrationNativePlatformPublicCoinEmbedding.embed
      (RegistrationNativePlatformPublicFrontend.embedLocal ∘ₛ RegistrationNativePlatformPublicFrontend.buildEmbedding),
    RegistrationNativePlatformSecretWordFrontendPrograms.build_embedding]

variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]

theorem build (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (reserve : StateT Platform ProbComp Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (handle : Nat) (application : Option (Slice U8)) (before : State source Platform) :
    simulateQ ((handler (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ RegistrationNativeSecretWordCheckedFrontend.realization candidate))
      (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed
        ((RegistrationNativePlatformPublicFrontend.executeLocal
          (RegistrationNativePlatformPublicFrontend.build setup sign view failure allocation erased helper writer reserve handle application source)).run (evaluate candidate before))) =
      Prod.map id (evaluate candidate) <$>
        simulateQ (handler setup wire route sign seed scalar candidate selected pairs publicKey challenge)
          ((RegistrationNativePlatformSecretWordFrontend.build setup sign view failure allocation erased helper writer reserve handle application source).run before) := by
  let nativeTree := (simulateQ (RegistrationNativePlatformServerFrontendCompiler.target (n := n) setup.source view failure allocation erased helper sign writer reserve)
    ((RegistrationNativePlatformServerFrontendProgram.program handle application).run (before.1.server.eval candidate))).run (before.1.environment.receipts, before.2)
  let wordTree := ((RegistrationNativePlatformSecretWordBuild.body (n := n) setup.source view failure allocation erased helper sign writer reserve handle application).run before.1.server).run (before.1.environment.receipts, before.2)
  have low :
      simulateQ ((handler setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ
        RegistrationNativeSecretWordCheckedFrontend.realization candidate) ∘ₛ
        (RegistrationNativePublicFrontend.liftLocal false ∘ₛ RegistrationNativePlatformSecretWordBuild.nativeEmbedding)) nativeTree =
      Prod.map (Prod.map id (RegistrationNativeSecretWordMessage.ServerState.eval candidate)) id <$>
        simulateQ (handler setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ
          (RegistrationNativeSecretWordInterface.liftLocal false ∘ₛ RegistrationNativePlatformSecretWordBuild.wordEmbedding)) wordTree := by
    funext current
    simpa only [map_apply, Prod.map_def, id_eq, nativeTree, wordTree, StateT.run] using
      RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildEmbedding.body_source
        setup wire route sign seed scalar candidate selected pairs publicKey challenge view failure allocation erased helper writer reserve handle application
        before.1.server (before.1.environment.receipts, before.2) current
  have physicalSource := congrArg (simulateQ (handler (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ
    RegistrationNativeSecretWordCheckedFrontend.realization candidate)) (physical (KemSK := KemSK) nativeTree)
  simp only [QueryImpl.simulateQ_compose] at physicalSource low
  have compared := physicalSource.trans low
  have outer := congrArg (fun action => (fun result => (RegistrationNativePlatformPublicFrontend.responseBytes result.1.1,
    (({ server := result.1.2, beacons := before.1.beacons,
        environment := { before.1.environment with receipts := result.2.1, recordRequests := [] },
        parsedAccepts := before.1.parsedAccepts } : RegistrationNativePublicFrontend.State source), result.2.2))) <$> action) compared
  simpa only [RegistrationNativePlatformPublicFrontend.executeLocal, RegistrationNativePlatformPublicFrontend.build,
    RegistrationNativePlatformSecretWordFrontend.build, evaluate, RegistrationNativeSecretWordMessage.State.eval,
    StateT.run, simulateQ_map, QueryImpl.simulateQ_compose, Functor.map_map, Prod.map_def, id_eq,
    nativeTree, wordTree] using outer

#guard_full_output_values build includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildEmbedding.body_source, physical, RegistrationNativePlatformSecretWordFrontendPrograms.build_embedding]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildCallback

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildCallback.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildCallback.build
