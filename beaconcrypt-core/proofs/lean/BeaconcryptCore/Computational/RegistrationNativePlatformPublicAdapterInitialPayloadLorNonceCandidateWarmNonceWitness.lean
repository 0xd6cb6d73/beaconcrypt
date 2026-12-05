-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences
/-! The actual unfiltered nonce source is run on the executable marked frontend block tree. The original global nonce and slot invariants observe exactly the retained actual callback blocks, so a real bad receipt yields two actual Server demand positions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (Source)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation)
variable {n : Nat} {ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}



open BeaconcryptCore.Refinement
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice)
variable {P E : Type} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (key : CtxKey)





open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer (view)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (State Source embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal (table)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate)

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish (project cleanLocal)

variable (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (placeholder : ratchet.RatchetMaterial)

open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl Traces)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend (Event frontEvent isBuild)
private abbrev Block (n : Nat) := RegistrationNativeRawAdapter.TypedSpec.Domain × List (Event n)
local notation "controller" => RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire mldsa sign
  selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
local notation "actual" => RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key




open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger (trackedLogged Charged)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks (trackerEvent)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree (blockLog)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (log_trace)
omit primitive in
private theorem tracked_grows (close : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK)
      (StateT (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
        (OracleComp AdaptiveCtxDynamicKnownKeys.Spec)))
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK).Domain)
    (inner : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × List (Event n)) × Tracker n)
    (result : (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK).Range query ×
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × List (Event n)) × Tracker n))
    (member : result ∈ support ((trackedLogged close query).run inner)) :
    result.2.1.2 = inner.1.2 ++ (trackerEvent query result.1).toList := by
  cases query with
  | inr active =>
    have unfolded : (trackedLogged close (.inr active)).run inner = pure ((), (inner.1, { inner.2 with active := active })) := rfl
    rw [unfolded, mem_support_pure_iff] at member
    subst member
    exact (List.append_nil _).symm
  | inl query =>
    have unfolded : (trackedLogged close (.inl query)).run inner =
        (fun result => (result.1, ((result.2, inner.1.2 ++ (frontEvent query result.1).toList),
          RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.annotate query result.1 inner.2))) <$>
          (close query).run inner.1.1 := by
      simp only [trackedLogged, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler,
        RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged, StateT.run, Functor.map_map]
    rw [unfolded, support_map] at member
    obtain ⟨middle, _, rfl⟩ := member
    rfl

variable (nonces : Slot n → CtxNonce)
local notation "closure" => RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler
  setup codec route wire sign seed scalar candidate provider nonces

noncomputable def compiled (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P) :=
  (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.handler (n := n)
    setup wire sign checks mldsa selectedOwner selectedAccept (setup.dh.publicKey scalar) keyView failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work).run (before,[])
local notation "raw" => compiled (n := n) setup wire sign scalar checks mldsa selectedOwner selectedAccept keyView failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder

noncomputable def logged (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) (tracker : Tracker n) :=
  (simulateQ (trackedLogged closure) (raw work frontBefore)).run ((closeBefore,[]),tracker)
local notation "loggedRun" => logged setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept keyView failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces

noncomputable def run (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) (tracker : Tracker n)
    (state : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) :=
  (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
    RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key) (loggedRun work frontBefore closeBefore tracker)).run state

/-- The global log of the actual closure/tracker execution is exactly its retained actual callback block flattening. -/
theorem events_source (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) (tracker : Tracker n)
    (result : (A × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n))) ×
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × List (Event n)) × Tracker n))
    (supported : result ∈ support (loggedRun work frontBefore closeBefore tracker)) :
    blockLog result.1.2.2 = result.2.1.2 := by
  obtain ⟨observed,traced,sameValue,sameLog⟩ := log_trace trackerEvent (trackedLogged closure) (fun state => state.1.2)
    (tracked_grows closure) (raw work frontBefore) ((closeBefore,[]),tracker) result supported
  have sameEvents := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.same_events
    setup wire sign checks mldsa selectedOwner selectedAccept (setup.dh.publicKey scalar) keyView failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder work frontBefore observed traced
  simp only [List.nil_append] at sameLog
  rw [sameValue]
  exact sameEvents.trans sameLog.symm
local notation "inputOf" => RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar
local notation "insideOf" => RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh seed (setup.dh.publicKey scalar))

/-- An actual unfiltered nonce-reuse receipt implies two distinct actual Server demand positions at the same selected complete input. The original global source invariants supply every intermediate event fact internally. -/
theorem bad_repeated (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) (tracker : Tracker n)
    (state : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State)
    (initialKeys : RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.Slots inputOf insideOf candidate closeBefore.1.keys [])
    (clear : state.2 = false) (fresh : state.1.selected.1.usedNonces = [])
    (result : ((A × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n))) ×
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × List (Event n)) × Tracker n)) ×
      RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State)
    (supported : result ∈ support (run setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore tracker state))
    (bad : result.2.2 = true) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences.DemandRepeated inputOf insideOf candidate
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences.serverDemands result.1.1.2.2) := by
  change result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
    RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key) (loggedRun work frontBefore closeBefore tracker)).run state) at supported
  have innerMember : result.1 ∈ support (loggedRun work frontBefore closeBefore tracker) := by
    apply OracleComp.support_simulateQ_run'_subset
      (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key) _ state
    rw [StateT.run'_eq,support_map]
    exact Set.mem_image_of_mem Prod.fst supported
  have initial : Charged ([] : List (Event n)) state := by
    refine ⟨fun raised => ?_,fun nonempty => (nonempty fresh).elim⟩
    rw [clear] at raised
    cases raised
  have charged := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.charged
    setup codec route wire sign seed scalar candidate provider nonces RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key
    (raw work frontBefore) ((closeBefore,[]),tracker) state initial result supported
  have slots := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.slots
    setup codec route wire sign seed scalar candidate provider nonces (raw work frontBefore) ((closeBefore,[]),tracker) initialKeys result.1 innerMember
  have sameEvents := events_source setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept keyView failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore tracker result.1 innerMember
  have rawMember : result.1.1 ∈ support (raw work frontBefore) := by
    apply OracleComp.support_simulateQ_run'_subset (trackedLogged closure) _ ((closeBefore,[]),tracker)
    rw [StateT.run'_eq,support_map]
    exact Set.mem_image_of_mem Prod.fst innerMember
  have good := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.program_good
    setup wire sign checks mldsa selectedOwner selectedAccept (setup.dh.publicKey scalar) keyView failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder work frontBefore result.1.1 rawMember
  apply RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences.nonce_demands
    selectedSlot inputOf insideOf candidate result.1.2.1.1.1.keys result.1.1.2.2 good
  · simpa only [← sameEvents,blockLog] using slots
  · simpa only [← sameEvents,blockLog] using charged.1 bad

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness.compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness.compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness.logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness.logged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness.run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness.run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness.events_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness.events_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness.bad_repeated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness.bad_repeated
