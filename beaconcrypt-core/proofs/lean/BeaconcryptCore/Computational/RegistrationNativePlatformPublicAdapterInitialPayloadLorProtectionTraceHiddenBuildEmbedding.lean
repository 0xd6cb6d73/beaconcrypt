-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosingSource
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordBuild
/-! The corrected Build's free material dictionary uses the actual hidden service at the evaluated address, without forcing a known material reply. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildEmbedding
open PqxdhServerAuthExperiment (Setup)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend (State native handler)
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I}
/-- The actual hidden material callback treats a literal evaluated descriptor exactly as that original symbolic descriptor; all other Build leaves are literal. -/
theorem dictionary (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) :
    ((handler (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ
      RegistrationNativeSecretWordCheckedFrontend.realization candidate) ∘ₛ
      (RegistrationNativePublicFrontend.liftLocal false ∘ₛ RegistrationNativePlatformSecretWordBuild.nativeEmbedding)) ∘ₛ
        RegistrationNativePlatformSecretWordBuild.realize candidate =
    handler setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ
      (RegistrationNativeSecretWordInterface.liftLocal false ∘ₛ RegistrationNativePlatformSecretWordBuild.wordEmbedding) := by
  funext query before
  rcases query with message | effect | coin
  all_goals simp only [QueryImpl.apply_compose, RegistrationNativePlatformSecretWordBuild.realize,
    RegistrationNativePlatformSecretWordBuild.nativeEmbedding, RegistrationNativePlatformSecretWordBuild.wordEmbedding,
    RegistrationNativePublicFrontend.liftLocal, RegistrationNativeSecretWordInterface.liftLocal,
    RegistrationNativePlatformBeaconMaterialInterpreter.demand, RegistrationNativeSecretWordInterface.demand,
    RegistrationBeaconReferenceCompiler.effect, RegistrationNativeSecretWordInterface.effect,
    RegistrationNativeSecretWordCheckedFrontend.realization, simulateQ_spec_query, handler]
  all_goals rfl
/-- The full corrected Build body has the same actual hidden execution after symbolic Server reference evaluation, including take-before-hash and every failure. -/
theorem body_source {Platform E : Type} [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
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
    (simulateQ ((handler setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ
      RegistrationNativeSecretWordCheckedFrontend.realization candidate) ∘ₛ
      (RegistrationNativePublicFrontend.liftLocal false ∘ₛ RegistrationNativePlatformSecretWordBuild.nativeEmbedding))
      ((simulateQ (RegistrationNativePlatformServerFrontendCompiler.target setup.source view failure allocation erased helper sign writer reserve)
        ((RegistrationNativePlatformServerFrontendProgram.program handle application).run (server.eval candidate))).run platform)).run before =
    Prod.map (Prod.map (Prod.map id (RegistrationNativeSecretWordMessage.ServerState.eval candidate)) id) id <$>
      (simulateQ (handler setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ
        (RegistrationNativeSecretWordInterface.liftLocal false ∘ₛ RegistrationNativePlatformSecretWordBuild.wordEmbedding))
        (((RegistrationNativePlatformSecretWordBuild.body setup.source view failure allocation erased helper sign writer reserve handle application).run server).run platform)).run before := by
  have low := RegistrationNativePlatformSecretWordBuild.body_source (n := n) setup.source view failure allocation erased helper sign writer reserve candidate handle application server platform
  have interpreted := congrArg (simulateQ ((handler setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ
    RegistrationNativeSecretWordCheckedFrontend.realization candidate) ∘ₛ
    (RegistrationNativePublicFrontend.liftLocal false ∘ₛ RegistrationNativePlatformSecretWordBuild.nativeEmbedding))) low.symm
  simp only [simulateQ_map, ← QueryImpl.simulateQ_compose, dictionary] at interpreted
  simpa only [StateT.run_map, Prod.map_def, id_eq] using congrArg (fun action => action.run before) interpreted
#guard_full_output_values body_source includes [dictionary, RegistrationNativePlatformSecretWordBuild.body_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildEmbedding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildEmbedding.dictionary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildEmbedding.dictionary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildEmbedding.body_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildEmbedding.body_source
