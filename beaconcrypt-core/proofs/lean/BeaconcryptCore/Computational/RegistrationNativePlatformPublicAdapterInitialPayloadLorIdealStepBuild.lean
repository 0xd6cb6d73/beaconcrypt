-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback
/-! Ideal step for Build of the initial-payload left-or-right proof.

This module proves the per-query premise of `LorMaskedProjection.masked_projection_cross` for every Build query of the flattened ideal family `LorIdealStepFrame.family`, with the projection `LorIdealStepFrame.project` and the bad predicate `LorIdealStepFrame.bad s`: the ordinary Build (any session, any payload) and the challenge Build.

An ordinary Build does not read the challenge bit, so its step is the exact Build congruence of `LorIdealStepBuildFrame.build_congruent`. For the challenge, the step is first reduced to one state by the same congruence (at the fixed bit), and then the two challenge bits are compared from that state. A refused challenge (already selected, or inadmissible operands) is a pure transcript update. An accepted challenge marks the tracker active, sends one native Build with the chosen alternative, marks the tracker inactive and records the public target. The marked parser forgets its legacy ledger and turns the native Build into one typed Build with the converted application (`ledger_build`), so after the projection the whole query is a fixed function of the typed frontend Build (`challenge_project`). The masked observation of that function depends only on `LorIdealStepBuildCallback.observe s`: once the challenge is recorded and the tracker is inactive, the state is bad exactly when the tracker did not record slot `s`. The two typed Builds have the same observed law by `LorIdealStepBuildCallback.callback_step`, whose content is: the preparation is common, a refused or other-slot or known-material demand ends bad on both sides, and the selected-slot stage has the same public random law for equal-length applications (`IdealSelectedSource.application_equal`).

Premises of the challenge step, each a structural fact about the reachable states of the slot client rather than an assumption: `selectedSlot = s.val` (the per-slot client instantiates the selected index by the analysed slot), and the challenge invariant `x.1.selected = none → tracker.selected = none` (no slot is recorded before the challenge, because the tracker records only during the marked challenge query). Without the invariant the step is false (a state with a recorded slot `s` before the challenge would make a known-material challenge Build good and bit-dependent), so a consumer must use an invariant-restricted masked projection; the invariant is preserved by every query. No cryptographic assumption, loss term or execution premise is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open AdaptiveCtxReceive (RawDecoder ReceiveSpec ReceiveState)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService (Context)
variable {n : Nat} {P E ι KemSK ProviderState Reader Response : Type} {base : OracleSpec ι}

/-- A map that depends on its argument only through an observation inherits equality in distribution of that observation. -/
theorem factor_map {A B W : Type} (observation : A → B) (outcome : A → W)
    (factor : ∀ first second, observation first = observation second → outcome first = outcome second)
    (work other : ProbComp A) (same : observation <$> work =ᵈ observation <$> other) :
    outcome <$> work =ᵈ outcome <$> other := by
  intro event
  have lifted : (fun value => event (outcome value)) =
      fun value => (fun seen => ∃ witness, observation witness = seen ∧ event (outcome witness)) (observation value) := by
    funext value
    apply propext
    exact ⟨fun held => ⟨value, rfl, held⟩, fun ⟨witness, equal, held⟩ => factor witness value equal ▸ held⟩
  have transported := same (fun seen => ∃ witness, observation witness = seen ∧ event (outcome witness))
  simp only [prEvent_map] at transported ⊢
  rw [lifted]
  exact transported

/-- The challenge operands convert to typed applications that are both absent or both present with equal lengths. -/
theorem application_lengths (left right : Slice U8)
    (same : (TranscriptAuthParts.absSlice left).length = (TranscriptAuthParts.absSlice right).length) :
    ∃ leftSlice rightSlice,
      RegistrationNativeRawAdapter.application (some (TranscriptAuthParts.absSlice left)) = some leftSlice ∧
      RegistrationNativeRawAdapter.application (some (TranscriptAuthParts.absSlice right)) = some rightSlice ∧
      leftSlice.val.length = rightSlice.val.length := by
  have bounded : ∀ slice : Slice U8, (TranscriptAuthParts.absSlice slice).length ≤ Std.Usize.max := fun slice => by
    simpa only [TranscriptAuthParts.absSlice, List.length_map] using slice.property
  refine ⟨⟨(TranscriptAuthParts.absSlice left).map BeaconcryptCore.Refinement.ProtocolComposition.concreteByte, by
      simpa only [List.length_map] using bounded left⟩,
    ⟨(TranscriptAuthParts.absSlice right).map BeaconcryptCore.Refinement.ProtocolComposition.concreteByte, by
      simpa only [List.length_map] using bounded right⟩, ?_, ?_, ?_⟩
  · unfold RegistrationNativeRawAdapter.application
    simp only [Option.getD_some, bounded left, ↓reduceDIte]
  · unfold RegistrationNativeRawAdapter.application
    simp only [Option.getD_some, bounded right, ↓reduceDIte]
  · simpa only [List.length_map] using same

section Family
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (decode : RawDecoder)

local notation "LEDGER" => RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.ledger setup checks codec route wire source
  sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
  erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds decode
local notation "FRONT" => RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.frontend setup checks codec route wire source
  sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
  erased helper writer selectedSlot knownKeys placeholder decode

/-- A private marker below the monitor only sets the tracker's activity flag. -/
theorem marker_run (active : Bool)
    (state : RegistrationNativeLedger.State × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      Context n KemSK ProviderState)) :
    (LEDGER (.inr active)).run state =
      pure ((), (state.1, (state.2.1, ((state.2.2.1.1, { state.2.2.1.2 with active := active }), state.2.2.2)))) :=
  rfl

/-- The marked parser turns a native Build into one typed Build with the converted application, and its legacy ledger is forgotten. -/
theorem ledger_build (session : Nat) (payload : Option Pqxdh.Bytes) (ledgerState : RegistrationNativeLedger.State)
    (rest : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P × Context n KemSK ProviderState) :
    (fun result => (result.1, result.2.2)) <$> (LEDGER (.inl (.inl (.inr (.build session payload))))).run (ledgerState, rest) =
      (fun result => (RegistrationNativeRawAdapter.responseOption result.1, result.2)) <$>
        (FRONT (.inl (.inr (.build session (RegistrationNativeRawAdapter.application payload))))).run rest := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.ledger
  rw [stack_apply, Functor.map_map]
  have parsed : Prod.fst <$> (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler setup.source.crypto wire serverKeyId
      bounds (.inl (.inl (.inr (.build session payload))))).run ledgerState =
      simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.typed
        (RegistrationNativeInterface.project .P (.inl (.inr (.build session payload))) <$>
          RegistrationNativeRawAdapter.adapter wire (.inr (.build session payload))) := by
    show Prod.fst <$> simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.typed
      ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.original setup.source.crypto wire serverKeyId bounds
        (.inl (.inr (.build session payload)))).run ledgerState) = _
    rw [← simulateQ_map, RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarked.original_core setup.source.crypto wire
      serverKeyId bounds (.inr (.build session payload)) ledgerState]
  have expand : (fun result => ((result.1.1, (result.1.2, result.2)).1, (result.1.1, (result.1.2, result.2)).2.2)) <$>
      (simulateQ FRONT ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler setup.source.crypto wire serverKeyId bounds
        (.inl (.inl (.inr (.build session payload))))).run ledgerState)).run rest =
      (simulateQ FRONT (Prod.fst <$> (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler setup.source.crypto wire
        serverKeyId bounds (.inl (.inl (.inr (.build session payload))))).run ledgerState)).run rest := by
    rw [simulateQ_map, StateT.run_map]
  rw [expand, parsed]
  simp only [RegistrationNativeRawAdapter.adapter, simulateQ_map, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.typed, StateT.run_map, Functor.map_map]
  rfl

local notation "FAMILY" => RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.family setup checks codec route wire source
  sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
  erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds decode

/-- The monitor after an accepted challenge with native reply `reply`. -/
def acceptedMonitor (session : Nat) (left right : Slice U8) (before : Monitor)
    (reply : Option PqxdhServerRegistrationPublication.Response) : Monitor :=
  { before with
    available := Function.update before.available session false
    selected := some ⟨session, before.available session, before.transcript⟩
    transcript := before.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right reply] }

/-- After the projection, an accepted challenge is a fixed function of the typed frontend Build with the converted chosen application, run with the tracker marked active. -/
theorem challenge_project (bit : Bool) (session : Nat) (left right : Slice U8) (monitor : Monitor)
    (accepted : (!monitor.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right))
    (ledgerState : RegistrationNativeLedger.State) (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (tracker : Tracker n) (rest : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project <$>
        (FAMILY bit (.inr (.build session left right))).run (monitor, (ledgerState, (front, ((closeBefore, tracker), rest)))) =
      (fun result => (RegistrationNativeRawAdapter.responseOption result.1,
        (RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project
          (acceptedMonitor session left right monitor (RegistrationNativeRawAdapter.responseOption result.1)),
          ((), (RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject result.2.1,
            ((result.2.2.1.1, { result.2.2.1.2 with active := false }),
              (result.2.2.2.1, RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project result.2.2.2.2))))))) <$>
        (FRONT (.inl (.inr (.build session (RegistrationNativeRawAdapter.application
          (some (TranscriptAuthParts.absSlice (if bit then right else left)))))))).run
          (front, ((closeBefore, { tracker with active := true }), rest)) := by
  have chosen : (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge bit session left right).run monitor =
      (do
        let _ ← (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec.query (.inr true) :
          OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec Unit)
        let reply ← RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forward
          (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.nativeQuery
            (.inr (.build session (some (if bit then right else left)))))
        let _ ← (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec.query (.inr false) :
          OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec Unit)
        pure (reply, acceptedMonitor session left right monitor reply)) := by
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge, StateT.run, ite_eq_left accepted]
    rfl
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.family
  rw [stack_apply]
  erw [chosen]
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
    RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forward]
  rw [marker_run]
  simp only [pure_bind]
  have tail : ∀ outcome : RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Native.Range
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.nativeQuery
        (.inr (.build session (some (if bit then right else left))))) × (RegistrationNativeLedger.State ×
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P × Context n KemSK ProviderState)),
      ((LEDGER (.inr false)).run outcome.2 >>= fun after =>
        (simulateQ LEDGER (pure (outcome.1, acceptedMonitor session left right monitor outcome.1))).run after.2) =
      pure ((outcome.1, acceptedMonitor session left right monitor outcome.1),
        (outcome.2.1, (outcome.2.2.1, ((outcome.2.2.2.1.1, { outcome.2.2.2.1.2 with active := false }), outcome.2.2.2.2)))) := by
    intro outcome
    rw [marker_run]
    simp only [pure_bind, simulateQ_pure, StateT.run_pure]
  rw [bind_congr tail, bind_pure_comp, Functor.map_map, Functor.map_map]
  show ((fun result : Option PqxdhServerRegistrationPublication.Response ×
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P × Context n KemSK ProviderState) =>
      (result.1, (RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project
          (acceptedMonitor session left right monitor result.1),
        ((), (RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject result.2.1,
          ((result.2.2.1.1, { result.2.2.1.2 with active := false }),
            (result.2.2.2.1, RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project result.2.2.2.2))))))) ∘
      (fun result => (result.1, result.2.2))) <$>
      (LEDGER (.inl (.inl (.inr (.build session (some (TranscriptAuthParts.absSlice (if bit then right else left)))))))).run
        (ledgerState, (front, ((closeBefore, { tracker with active := true }), rest))) = _
  rw [comp_map, ledger_build, Functor.map_map]

/-- Same-state challenge comparison: from any state in which no slot was recorded before the challenge, the two challenge bits give the same masked projected law. -/
theorem challenge_same (s : Slot n) (chosen : selectedSlot = s.val) (session : Nat) (left right : Slice U8)
    (state : Monitor × (RegistrationNativeLedger.State × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      Context n KemSK ProviderState)))
    (invariant : state.1.selected = none → state.2.2.2.1.2.selected = none) :
    maskOut (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.bad s) <$>
        Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project <$>
          (FAMILY false (.inr (.build session left right))).run state =ᵈ
      maskOut (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.bad s) <$>
        Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project <$>
          (FAMILY true (.inr (.build session left right))).run state := by
  obtain ⟨monitor, ledgerState, front, ⟨closeBefore, tracker⟩, rest⟩ := state
  by_cases accepted : (!monitor.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)
  · have empty : tracker.selected = none := invariant (by
      simpa only [Bool.not_eq_true', Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using accepted.1)
    rw [challenge_project setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view
        failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId
        bounds decode false session left right monitor accepted,
      challenge_project setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view
        failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId
        bounds decode true session left right monitor accepted, Functor.map_map, Functor.map_map]
    obtain ⟨leftSlice, rightSlice, parsedLeft, parsedRight, lengths⟩ := application_lengths left right accepted.2.1
    erw [parsedLeft, parsedRight]
    refine factor_map (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback.observe s) _ ?_ _ _
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback.callback_step setup checks codec route wire source sign
        seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer selectedSlot knownKeys placeholder decode s chosen session leftSlice rightSlice lengths front closeBefore
        { tracker with active := true } rfl empty rest)
    rintro ⟨reply, frontAfter, ⟨closeAfter, trackerAfter⟩, knownAfter, historyAfter⟩
      ⟨reply', frontAfter', ⟨closeAfter', trackerAfter'⟩, knownAfter', historyAfter'⟩ equal
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback.observe] at equal
    by_cases hit : trackerAfter.selected = some s <;> by_cases hit' : trackerAfter'.selected = some s <;>
      simp only [hit, hit', ite_true, ite_false, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at equal
    · obtain ⟨rfl, sameFront, ⟨rfl, rfl⟩, rfl, sameHistory⟩ := equal
      simp only [sameFront, sameHistory]
    · simp only [maskOut, RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.bad,
        RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project, acceptedMonitor, Option.isSome_some, hit, hit',
        ne_eq, not_false_eq_true, and_self, ite_true]
  · have refused : ∀ bit, (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler bit
        (.inr (.build session left right))).run monitor =
        pure (none, { monitor with transcript := monitor.transcript ++
          [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right none] }) := by
      intro bit
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler,
        RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge, StateT.run, ite_eq_right accepted]
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.family
    rw [stack_apply, stack_apply, refused false, refused true]

/-- The masked step of `LorMaskedProjection.masked_projection_cross` for the challenge, for both bits and any two states with the same projection, provided no slot was recorded before the challenge in the first state and the selected index is the analysed slot. -/
theorem challenge_step (s : Slot n) (chosen : selectedSlot = s.val) (session : Nat) (left right : Slice U8) (bit bit' : Bool)
    (state state' : Monitor × (RegistrationNativeLedger.State × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      Context n KemSK ProviderState)))
    (same : RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project state =
      RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project state')
    (invariant : state.1.selected = none → state.2.2.2.1.2.selected = none) :
    maskOut (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.bad s) <$>
        Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project <$>
          (FAMILY bit (.inr (.build session left right))).run state =ᵈ
      maskOut (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.bad s) <$>
        Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project <$>
          (FAMILY bit' (.inr (.build session left right))).run state' := by
  rw [← RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.build_congruent setup checks codec route wire source sign
    seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds decode bit' (.inr (.build session left right)) trivial state
    state' same]
  have compare := challenge_same setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId
    bounds decode s chosen session left right state invariant
  cases bit <;> cases bit'
  · exact _root_.EvalDistEq.refl _
  · exact compare
  · exact compare.symm
  · exact _root_.EvalDistEq.refl _

/-- The masked step for an ordinary Build: it does not read the bit, so it is the exact Build congruence. -/
theorem ordinary_step (s : Slot n) (session : Nat) (payload : Option (Slice U8)) (bit bit' : Bool)
    (state state' : Monitor × (RegistrationNativeLedger.State × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      Context n KemSK ProviderState)))
    (same : RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project state =
      RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project state') :
    maskOut (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.bad s) <$>
        Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project <$>
          (FAMILY bit (.inl (.inr (.build session payload)))).run state =ᵈ
      maskOut (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.bad s) <$>
        Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project <$>
          (FAMILY bit' (.inl (.inr (.build session payload)))).run state' := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.build_congruent setup checks codec route wire source sign
    seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds decode bit (.inl (.inr (.build session payload))) trivial state
    state' same]
  exact _root_.EvalDistEq.refl _

/-- The masked step of `LorMaskedProjection.masked_projection_cross` for every Build query (ordinary Build or challenge), both bits and any two states with the same projection, under the challenge invariant of the first state and with the selected index equal to the analysed slot. -/
theorem build_step (s : Slot n) (chosen : selectedSlot = s.val) (bit bit' : Bool)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain)
    (build : RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.BuildQuery query)
    (state state' : Monitor × (RegistrationNativeLedger.State × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      Context n KemSK ProviderState)))
    (same : RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project state =
      RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project state')
    (invariant : state.1.selected = none → state.2.2.2.1.2.selected = none) :
    maskOut (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.bad s) <$>
        Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project <$> (FAMILY bit query).run state =ᵈ
      maskOut (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.bad s) <$>
        Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project <$> (FAMILY bit' query).run state' := by
  rcases query with (coin | command) | ⟨session, left, right⟩
  · exact build.elim
  · cases command with
    | build session payload =>
      exact ordinary_step setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view
        failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId
        bounds decode s session payload bit bit' state state' same
    | _ => exact build.elim
  · exact challenge_step setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view
      failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId
      bounds decode s chosen session left right bit bit' state state' same invariant

end Family

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.factor_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.factor_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.application_lengths' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.application_lengths

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.marker_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.marker_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.ledger_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.ledger_build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.acceptedMonitor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.acceptedMonitor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.challenge_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.challenge_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.challenge_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.challenge_same

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.challenge_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.challenge_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.ordinary_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.ordinary_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.build_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.build_step
