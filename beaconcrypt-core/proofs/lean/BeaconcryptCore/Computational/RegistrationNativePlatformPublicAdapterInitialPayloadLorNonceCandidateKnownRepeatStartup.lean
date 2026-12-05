-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownWordStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeatEvaluation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownLazyStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNativeBound
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockKnownLazy
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockCaps
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmTrackedMass
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateTrackedNativeSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockCoupling
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmStartMass
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBuildSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin
/-! Actual known-side repeated Server-demand probability reaches the same Word callback-block repetition event under the genuine byte-view source, with no message or KEM injectivity premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownRepeatStartup
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState (TState CState proj pi)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther (tracked native tracked_unfold tracked_program)

private theorem map_apply {M : Type → Type} [Monad M] [LawfulMonad M] {S X Y : Type}
    (observe : X → Y) (work : StateT S M X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

variable {n : Nat} {ι KemSK : Type} {base : OracleSpec ι}
variable {ProviderState Platform E : Type} [primitive : AdapterSealPrimitive.Operations]

variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (credential : RegistrationNativeMldsa.Credential source)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : RegistrationNativeHiddenInterpreter.Provider KemSK ProviderState)
    (key : CtxRomAuth.CtxKey) (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))


variable (placeholder : ratchet.RatchetMaterial) (budget : PqxdhDeploymentInterface.Budget)
variable (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) (slot : PqxdhRecordLiftInterface.Slot (budget.cap 4 + budget.cap 5))
    (started : RegistrationNativePublicStartup.Started source) (previous : Platform) (providerState : ProviderState)
    (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5))
local notation "actualSign" => RegistrationNativeMldsa.owned source started.credential
local notation "actualKey" => Prod.fst (materials slot)
local notation "knownKeys" => RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.knownOf (fun cell => Prod.fst (materials cell))
local notation "nonces" => fun cell => Prod.snd (materials cell)
local notation "bw" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "inputOf" => RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar
local notation "insideOf" => RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh seed (setup.dh.publicKey scalar))
open RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState (frontBefore closeBefore initialComponent trackedStart)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences (DemandRepeated)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure (serverLog)

local notation "nativeCodec" => CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)
local notation "nativeBackend" => RegistrationNativeSelectiveHiddenInterpreter.handler setup bw actualSign seed scalar candidate provider
local notation "nativeBlocks" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.nativeRawBlocks
  setup checks bw source actualSign selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer
local notation "controller" => RegistrationNativePlatformPublicFrontend.handler
  setup checks bw source actualSign selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer

variable (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
local notation "earlyProvider" => RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selectedOwner pairs publicKey challenge candidate
local notation "wordBefore" => (RegistrationNativeG3NativeStartupFields.word started.frontend,previous)

/-- Repeated actual known-side Server-demand mass is bounded by the same initialized Word repetition event, preserving actual positions through literal evaluation. -/
theorem repeated_le_word {A : Type} (serverKeyId : Aeneas.Std.U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (mode : PqxdhDeploymentInterface.Mode) (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) A)
    (bounded : RegistrationNativeInterface.Respects budget work)
    (emptySeeds : reached.seeds = PqxdhRecordLiftLazyTable.initial)
    (emptySessions : started.frontend.server.sessions = []) :
    Pr{let result ← (do
      let cells ← $ᵗ RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)
      Prod.fst <$> RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNativeBound.knownRun
        setup checks wire route source seed scalar candidate earlyProvider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer budget cells started previous none reached
        (RegistrationNativeFullCompiler.compile setup.source.crypto bw serverKeyId bounds mode work))}[
      DemandRepeated inputOf insideOf candidate (serverLog result.2.2)] ≤
    Pr{let result ← ((simulateQ (RegistrationNativeSecretWordRecoveryBound.bytes setup.source candidate)
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.wordRun (n := budget.cap 4 + budget.cap 5)
        setup checks wire source actualSign selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer route seed scalar serverKeyId bounds mode work wordBefore
        (RegistrationNativeG3NativeUniformAuditBound.ordinary reached) (RegistrationNativeSecretWordKemPool.empty,none)
        pairs publicKey challenge)).run' ∅)}[
      RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat.Repeated setup source seed scalar candidate result.1] := by
  classical
  have law := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownWordStartup.known_word_source
    (setup := setup) (checks := checks) (wire := wire) (route := route) (source := source) (seed := seed) (scalar := scalar)
    (candidate := candidate) (selectedOwner := selectedOwner) (selectedAccept := selectedAccept)
    (view := view) (failure := failure) (allocation := allocation) (reserveRegistration := reserveRegistration)
    (reservePeer := reservePeer) (reserveFrame := reserveFrame) (erased := erased) (helper := helper) (writer := writer)
    (budget := budget) (started := started) (previous := previous) (reached := reached)
    (pairs := pairs) (publicKey := publicKey) (challenge := challenge) serverKeyId bounds mode work bounded emptySeeds emptySessions
  have eventLaw := LazyOracleDiscard.LawEq.evalDist_eq (LazyOracleDiscard.LawEq.map
    (fun result : RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.NativeResult source A Platform =>
      decide (DemandRepeated inputOf insideOf candidate (serverLog result.2.2))) law)
  have eventEq := congrArg (fun distribution => distribution {true}) eventLaw
  simp only [← prEvent_eq_evalDist_singleton,prEvent_map,decide_eq_true_eq] at eventEq
  rw [eventEq]
  apply prEvent_mono_of_support
  intro result _supported repeated
  apply RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeatEvaluation.repeated_word
    setup source seed scalar candidate result.1
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.observation,Prod.map_def,id_eq] using repeated
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownRepeatStartup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownRepeatStartup.repeated_le_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownRepeatStartup.repeated_le_word
