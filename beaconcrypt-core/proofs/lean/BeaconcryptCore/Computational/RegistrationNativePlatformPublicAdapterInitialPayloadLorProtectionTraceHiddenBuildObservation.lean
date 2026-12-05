-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenDemandLogs
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace
/-! Instrument the literal public native Build before actual selective-hidden interpretation. The exact SDK source equation retains response bytes, all failure poststates and the same demanded-message log. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildObservation
open PqxdhServerAuthExperiment (Setup)
open PqxdhKemIndCca
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace (platformDemand serverEmbedding)
variable {n : Nat} {I KemSK P E A : Type} {base : OracleSpec I}
variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool) (source : RegistrationNativeMldsa.Source)
private abbrev ServiceResult := RegistrationNativePlatformServerMaterialFrontend.Result (alloc.vec.Vec U8) × RegistrationServerMaterialFrontend.State
private def localInstall (front : RegistrationNativePlatformPublicFrontend.State source P)
    (result : ServiceResult × PublicState P) : RustM (Option (U64 × Pqxdh.Bytes)) × RegistrationNativePlatformPublicFrontend.State source P :=
  (RegistrationNativePlatformPublicFrontend.responseBytes result.1.1,
    ({ front.1 with server := result.1.2, environment := { front.1.environment with receipts := result.2.1, recordRequests := [] } }, result.2.2))
local notation "nativeCompiler" => RegistrationNativePlatformServerFrontendCompiler.target (n := n)
  setup.source view failure allocation erased helper sign writer reserve
local notation "sdk" => RegistrationNativePlatformServerFrontendProgram.program

omit primitive in
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := bind_pure_comp _ _

private theorem build_tree (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicFrontend.State source P) :
    (simulateQ (traceImpl (platformDemand (n := n) (KemSK := KemSK)))
      ((RegistrationNativePlatformPublicFrontend.executeLocal
        (RegistrationNativePlatformPublicFrontend.build setup sign view failure allocation erased helper writer reserve handle application source)).run before)).run [] =
    Prod.map (localInstall source before) id <$>
      simulateQ (serverEmbedding (KemSK := KemSK))
        ((simulateQ (traceImpl (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.nativeDemand (n := n)))
          ((simulateQ nativeCompiler ((sdk handle application).run before.1.server)).run (before.1.environment.receipts,before.2))).run []) := by
  unfold RegistrationNativePlatformPublicFrontend.executeLocal RegistrationNativePlatformPublicFrontend.build
  simp only [StateT.run, simulateQ_map]
  rw [map_apply, ← QueryImpl.simulateQ_compose RegistrationNativePlatformPublicFrontend.embedLocal RegistrationNativePlatformPublicFrontend.buildEmbedding]
  have projected := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace.server_program (KemSK := KemSK)
    ((simulateQ nativeCompiler ((sdk handle application).run before.1.server)).run (before.1.environment.receipts,before.2)) []
  have mapped := congrArg (Functor.map (Prod.map (localInstall source before) id)) projected
  unfold localInstall at mapped ⊢
  simpa only [StateT.run, serverEmbedding] using mapped.symm
local notation "actual" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource.actual
  (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge
/-- Record the demanded message on the actual public Build callback before its complete hidden/World interpretation. -/
noncomputable def observed (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicFrontend.State source P ×
      (RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase × PqxdhRecordLiftWorld.State n)) :=
  (simulateQ actual (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed
    ((simulateQ (traceImpl (platformDemand (n := n) (KemSK := KemSK)))
      ((RegistrationNativePlatformPublicFrontend.executeLocal
        (RegistrationNativePlatformPublicFrontend.build setup sign view failure allocation erased helper writer reserve handle application source)).run before.1)).run []))).run before.2
/-- The observed actual public callback is the same actual interpreted native SDK body and its same demand log. -/
theorem body_source (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicFrontend.State source P ×
      (RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase × PqxdhRecordLiftWorld.State n)) :
    observed setup wire route sign seed scalar candidate selected pairs publicKey challenge view failure allocation erased helper writer reserve source handle application before =
    (fun result => ((localInstall source before.1 result.1.1, result.1.2), result.2)) <$>
      (simulateQ (actual ∘ₛ (RegistrationNativePlatformPublicCoinEmbedding.embed ∘ₛ serverEmbedding))
        ((simulateQ (traceImpl (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.nativeDemand (n := n)))
          ((simulateQ nativeCompiler ((sdk handle application).run before.1.1.server)).run (before.1.1.environment.receipts, before.1.2))).run [])).run before.2 := by
  unfold observed
  rw [build_tree]
  simp only [simulateQ_map, StateT.run_map, QueryImpl.simulateQ_compose]
  rfl
omit primitive in
private theorem trace_erases (work : OracleComp (RegistrationNativePlatformPublicFrontend.Spec n KemSK) A) (log : List RegistrationNativeRelatedFamily.Message) :
    Prod.fst <$> (simulateQ (traceImpl platformDemand) work).run log = work := by
  induction work using OracleComp.inductionOn generalizing log with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    simp only [traceImpl, StateT.run, map_bind, bind_assoc, pure_bind]
    apply bind_congr
    intro reply
    exact ih reply _

/-- Dropping only the demand log restores the literal public callback under the same actual hidden state and World. -/
theorem callback_erases (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicFrontend.State source P ×
      (RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase × PqxdhRecordLiftWorld.State n)) :
    Prod.map Prod.fst id <$> observed setup wire route sign seed scalar candidate selected pairs publicKey challenge
      view failure allocation erased helper writer reserve source handle application before =
    (simulateQ actual (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed
      ((RegistrationNativePlatformPublicFrontend.executeLocal
        (RegistrationNativePlatformPublicFrontend.build setup sign view failure allocation erased helper writer reserve handle application source)).run before.1))).run before.2 := by
  have erased := congrArg (fun tree => (simulateQ actual (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed tree)).run before.2)
    (trace_erases ((RegistrationNativePlatformPublicFrontend.executeLocal
      (RegistrationNativePlatformPublicFrontend.build setup sign view failure allocation erased helper writer reserve handle application source)).run before.1) [])
  simpa only [observed, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map_def, id_eq] using erased
#guard_full_output_values observed includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource.actual, RegistrationNativePlatformPublicFrontend.build, platformDemand]
#guard_full_output_values observed excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values body_source includes [build_tree, RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace.server_program]
#guard_full_output_values body_source excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values callback_erases includes [trace_erases]
#guard_full_output_values callback_erases excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildObservation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildObservation.observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildObservation.observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildObservation.body_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildObservation.body_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildObservation.callback_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildObservation.callback_erases
