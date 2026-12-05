-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureBuildMask
/-! The original low Build adapter and Word boundary retain one fixed reply while masking known-key seals. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata PeerMetadata : Type}
variable {I : Type} {base : OracleSpec I}

/-- The actual public low Build query with its original optional source slice. -/
def buildLowQuery (handle : Nat) (application : Option (Slice U8)) :
    RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain := .inl (.inr (.build handle application))

/-- The original Word Build call, in its fixed public response and ordered observation carrier. -/
noncomputable def buildWordWork
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex parsed : Nat)
    (session : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (handle : Nat) (application : Option (Slice U8)) :
    ServiceM n source P KemSK (Option PqxdhServerRegistrationPublication.Response ×
      List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)) :=
  wordQueries cfg rootIndex session (.low parsed (buildLowQuery handle application))

/-- The actual low model is kept in the same fixed public response carrier. -/
noncomputable def erasedLowBuild {K S : Type} (keep : Pqxdh.Bytes → K)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (handler : QueryImpl (ErasedKnownSpec K) (StateT S ProbComp))
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex parsed : Nat)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (handle : Nat) (application : Option (Slice U8))
    (before : SlotViewType n source P KemSK) (replay : S) :
    ProbComp (((Option PqxdhServerRegistrationPublication.Response ×
      List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)) ×
        SlotViewType n source P KemSK) × S) :=
  erasedLowWork keep handler cfg rootIndex world stop direction position parsed before replay (buildLowQuery handle application)

/-- Canonical raw application conversion is present for every actual valid source slice and retains its exact abstract bytes. -/
theorem build_application_round_trip (payload : Slice U8) :
    ∃ actual : Slice U8, RegistrationNativeRawAdapter.application (some (TranscriptAuthParts.absSlice payload)) = some actual ∧
      TranscriptAuthParts.absSlice actual = TranscriptAuthParts.absSlice payload := by
  have width : (TranscriptAuthParts.absSlice payload).length ≤ Usize.max := by
    simpa only [TranscriptAuthParts.absSlice, List.length_map] using payload.property
  have present : ∃ actual : Slice U8,
      RegistrationNativeRawAdapter.application (some (TranscriptAuthParts.absSlice payload)) = some actual := by
    simp only [RegistrationNativeRawAdapter.application, Option.getD_some, dite_eq_left width]
    exact ⟨_, rfl⟩
  obtain ⟨actual, present⟩ := present
  exact ⟨actual, present, by simpa only [Option.getD_some] using
    RegistrationNativeRawAdapter.application_bytes (some (TranscriptAuthParts.absSlice payload)) actual present⟩

/-- The existing raw and typed adapters only publish bytes and the SAME reached state from the actual Build execution. -/
theorem erased_low_build_step {K S : Type} (keep : Pqxdh.Bytes → K)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (handler : QueryImpl (ErasedKnownSpec K) (StateT S ProbComp))
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex parsed : Nat)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (handle : Nat) (application : Option (Slice U8))
    (before : SlotViewType n source P KemSK) (replay : S) :
    erasedLowBuild keep handler cfg rootIndex parsed world stop direction position handle application before replay =
      (fun result => (((RegistrationNativeRawAdapter.responseOption (typedBuildBytes result.1.1), []), result.1.2), result.2)) <$>
        ((simulateQ handler (simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((erasedBuild (source := source) cfg.setup.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
            cfg.allocation cfg.credential cfg.reservePeer cfg.helper cfg.writer handle
            (RegistrationNativeRawAdapter.application (application.map TranscriptAuthParts.absSlice))).run before)))).run replay) := by
  have apply_map {A B T : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
      (f : A → B) (work : StateT T m A) (state : T) :
      (f <$> work) state = (fun actual => (f actual.1, actual.2)) <$> work state := by
    change (f <$> work).run state = _
    rw [StateT.run_map]
    rfl
  simp only [erasedLowBuild, erasedLowWork, buildLowQuery, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
    RegistrationNativePlatformPublicAdapterInterface.nativeCore, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
    erasedRawTypedWork, erasedTypedWork, typedRetainedWork, erasedLiftObserved, StateT.run, apply_map,
    simulateQ_map]
  dsimp only [LowReplyAt, RawTypedReplyAt, TypedReplyAt]
  have apply_build := apply_map typedBuildBytes
    (erasedBuild (source := source) cfg.setup.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
      cfg.allocation cfg.credential cfg.reservePeer cfg.helper cfg.writer handle
      (RegistrationNativeRawAdapter.application (application.map TranscriptAuthParts.absSlice))) before
  rw [apply_build]
  simp only [simulateQ_map, apply_map, Functor.map_map]
  rfl

/-- The actual public raw conversion and response publication preserve the payload-only masked law. -/
theorem low_build_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex parsed : Nat) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (handle : Nat) (left right : Slice U8)
    (agree : PayloadAgree keep (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskStampedOutcome <$>
      erasedLowBuild keep (erasedStampedKnownReduction keep (pairKnownSeen stamp) decode crypto) cfg rootIndex parsed
        world stop direction position handle (some left) beforeWord (next, (counter, false), before.1, receiveView keep before.2) =ᵈ
    maskStampedOutcome <$>
      erasedLowBuild keep (erasedStampedKnownReduction keep (pairKnownSeen stamp) decode crypto) cfg rootIndex parsed
        world stop direction position handle (some right) beforeWord (next, (counter, false), before.1, receiveView keep before.2) := by
  obtain ⟨leftSlice, leftActual, leftBytes⟩ := build_application_round_trip left
  obtain ⟨rightSlice, rightActual, rightBytes⟩ := build_application_round_trip right
  rw [erased_low_build_step, erased_low_build_step]
  simp only [Option.map_some, leftActual, rightActual]
  let publish := fun actual : Option (RustM (Option (U64 × alloc.vec.Vec U8))) × SlotViewType n source P KemSK =>
    ((RegistrationNativeRawAdapter.responseOption (typedBuildBytes actual.1),
      ([] : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle))), actual.2)
  have law := (build_payload_erased_masked keep stamp respects decode
    RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto cfg.setup.source world stop direction position fits
    cfg.allocation cfg.credential cfg.reservePeer cfg.helper cfg.writer handle leftSlice rightSlice
    (by simpa only [leftBytes, rightBytes] using agree) beforeWord next counter before).map (Option.map (Prod.map publish id))
  simpa only [maskedErasedRun, Functor.map_map, maskStampedOutcome, maskKnownSeen_map, Prod.map, id_eq, publish] using law

/-- The original stamped compiler preserves the complete fixed-carrier Word Build result. -/
theorem build_word_compiled_stamped {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex parsed : Nat)
    (session : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction stamp decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position)
            ((buildWordWork cfg rootIndex parsed session handle application).run before))).run (next, replay) =
      erasedLowBuild keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex parsed world stop direction position
        handle application (slotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  have law := v_all_compiled_stamped keep stamp respects cfg rootIndex session direction position fits decode crypto world stop
    (.low parsed (buildLowQuery handle application)) before next replay
  simp only [buildWordWork, erasedLowBuild]
  convert law using 1
  rfl

/-- From projection-equal entering states, the two Build payloads have the same complete masked Word law. -/
theorem build_step_stamped {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex parsed : Nat)
    (session : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (handle : Nat) (left right : Slice U8)
    (payload : PayloadAgree keep (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (before after : State n source P KemSK) (nextLeft nextRight : Nat) (counterLeft counterRight : C)
    (leftReplay rightReplay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (same : stampedStateProjection keep direction position (before, nextLeft, counterLeft, leftReplay) =
      stampedStateProjection keep direction position (after, nextRight, counterRight, rightReplay)) :
    maskStampedOutcome <$>
      (Prod.map (Prod.map id (slotView direction position))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position)
            ((buildWordWork cfg rootIndex parsed session handle (some left)).run before))).run
          (nextLeft, (counterLeft, false), leftReplay)) =ᵈ
    maskStampedOutcome <$>
      (Prod.map (Prod.map id (slotView direction position))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position)
            ((buildWordWork cfg rootIndex parsed session handle (some right)).run after))).run
          (nextRight, (counterRight, false), rightReplay)) := by
  rw [build_word_compiled_stamped keep (pairKnownSeen stamp) (pairKnownSeen_class stamp respects)
      cfg rootIndex parsed session decode crypto world stop direction position fits,
    build_word_compiled_stamped keep (pairKnownSeen stamp) (pairKnownSeen_class stamp respects)
      cfg rootIndex parsed session decode crypto world stop direction position fits]
  simp only [stampedStateProjection, Prod.mk.injEq] at same
  rcases same with ⟨wordSame, nextSame, counterSame, reductionSame, receiveSame⟩
  rw [← wordSame, ← nextSame, ← counterSame, ← reductionSame, ← receiveSame]
  exact low_build_payload_masked keep stamp respects cfg rootIndex parsed decode crypto world stop direction position fits
    handle left right payload (slotView direction position before) nextLeft counterLeft leftReplay

/-- The actual known-key mask event has the same law on both payload executions. -/
theorem build_step_known_event {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex parsed : Nat)
    (session : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (handle : Nat) (left right : Slice U8)
    (payload : PayloadAgree keep (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (before after : State n source P KemSK) (nextLeft nextRight : Nat) (counterLeft counterRight : C)
    (leftReplay rightReplay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (same : stampedStateProjection keep direction position (before, nextLeft, counterLeft, leftReplay) =
      stampedStateProjection keep direction position (after, nextRight, counterRight, rightReplay)) :
    (fun result => result.2.2.1.2) <$>
      (simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((buildWordWork cfg rootIndex parsed session handle (some left)).run before))).run
        (nextLeft, (counterLeft, false), leftReplay) =ᵈ
    (fun result => result.2.2.1.2) <$>
      (simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((buildWordWork cfg rootIndex parsed session handle (some right)).run after))).run
        (nextRight, (counterRight, false), rightReplay) := by
  have law := (build_step_stamped keep stamp respects cfg rootIndex parsed session decode crypto world stop direction position fits
    handle left right payload before after nextLeft nextRight counterLeft counterRight leftReplay rightReplay same).map Option.isNone
  simpa only [Functor.map_map, maskStampedOutcome, maskKnownSeen_isNone, Prod.map, id_eq] using law

/-- The plain Build step forgets the trivial stamp while retaining the same observable known-key mask. -/
theorem build_step {K : Type} (keep : Pqxdh.Bytes → K)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex parsed : Nat)
    (session : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (handle : Nat) (left right : Slice U8)
    (payload : PayloadAgree keep (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (before after : State n source P KemSK) (nextLeft nextRight : Nat)
    (leftReplay rightReplay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (same : stateProjection keep direction position (before, nextLeft, leftReplay) =
      stateProjection keep direction position (after, nextRight, rightReplay)) :
    forgetUnitStamp <$> (maskStampedOutcome <$>
      (Prod.map (Prod.map id (slotView direction position))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction (pairKnownSeen (fun _ (_ : Unit) => ())) decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position)
            ((buildWordWork cfg rootIndex parsed session handle (some left)).run before))).run
          (nextLeft, ((), false), leftReplay))) =ᵈ
    forgetUnitStamp <$> (maskStampedOutcome <$>
      (Prod.map (Prod.map id (slotView direction position))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction (pairKnownSeen (fun _ (_ : Unit) => ())) decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position)
            ((buildWordWork cfg rootIndex parsed session handle (some right)).run after))).run
          (nextRight, ((), false), rightReplay))) := by
  have respects : ClassDependent (fun _ (_ : Unit) => ()) := by
    intro _ _ _ _
    rfl
  have seeded : stampedStateProjection keep direction position (before, nextLeft, (), leftReplay) =
      stampedStateProjection keep direction position (after, nextRight, (), rightReplay) := by
    simpa [stateProjection, stampedStateProjection, Prod.mk.injEq] using same
  exact (build_step_stamped keep _ respects cfg rootIndex parsed session decode crypto world stop direction position fits
    handle left right payload before after nextLeft nextRight () () leftReplay rightReplay seeded).map forgetUnitStamp

/-- S1 at the initial server-to-beacon cell, with only the approved payload prefix and entering projection premises. -/
theorem initial_build_step_stamped {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex parsed : Nat)
    (session : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (fits : Fits keep .serverToBeacon 0)
    (handle : Nat) (left right : Slice U8)
    (payload : PayloadAgree keep (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (before after : State n source P KemSK) (nextLeft nextRight : Nat) (counterLeft counterRight : C)
    (leftReplay rightReplay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (same : stampedStateProjection keep .serverToBeacon 0 (before, nextLeft, counterLeft, leftReplay) =
      stampedStateProjection keep .serverToBeacon 0 (after, nextRight, counterRight, rightReplay)) :
    maskStampedOutcome <$>
      (Prod.map (Prod.map id (slotView .serverToBeacon 0))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop .serverToBeacon 0)
            ((buildWordWork cfg rootIndex parsed session handle (some left)).run before))).run
          (nextLeft, (counterLeft, false), leftReplay)) =ᵈ
    maskStampedOutcome <$>
      (Prod.map (Prod.map id (slotView .serverToBeacon 0))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop .serverToBeacon 0)
            ((buildWordWork cfg rootIndex parsed session handle (some right)).run after))).run
          (nextRight, (counterRight, false), rightReplay)) := by
  exact build_step_stamped keep stamp respects cfg rootIndex parsed session decode crypto world stop .serverToBeacon 0 fits
    handle left right payload before after nextLeft nextRight counterLeft counterRight leftReplay rightReplay same

/-- S1 at the initial server-to-beacon cell, with only the approved payload prefix and entering projection premises. -/
theorem initial_build_step {K : Type} (keep : Pqxdh.Bytes → K)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex parsed : Nat)
    (session : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (fits : Fits keep .serverToBeacon 0)
    (handle : Nat) (left right : Slice U8)
    (payload : PayloadAgree keep (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (before after : State n source P KemSK) (nextLeft nextRight : Nat)
    (leftReplay rightReplay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (same : stateProjection keep .serverToBeacon 0 (before, nextLeft, leftReplay) =
      stateProjection keep .serverToBeacon 0 (after, nextRight, rightReplay)) :
    forgetUnitStamp <$> (maskStampedOutcome <$>
      (Prod.map (Prod.map id (slotView .serverToBeacon 0))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction (pairKnownSeen (fun _ (_ : Unit) => ())) decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop .serverToBeacon 0)
            ((buildWordWork cfg rootIndex parsed session handle (some left)).run before))).run
          (nextLeft, ((), false), leftReplay))) =ᵈ
    forgetUnitStamp <$> (maskStampedOutcome <$>
      (Prod.map (Prod.map id (slotView .serverToBeacon 0))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction (pairKnownSeen (fun _ (_ : Unit) => ())) decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop .serverToBeacon 0)
            ((buildWordWork cfg rootIndex parsed session handle (some right)).run after))).run
          (nextRight, ((), false), rightReplay))) := by
  exact build_step keep cfg rootIndex parsed session decode crypto world stop .serverToBeacon 0 fits
    handle left right payload before after nextLeft nextRight leftReplay rightReplay same

#guard_full_output_values buildWordWork includes [wordQueries]
#guard_full_output_values erasedLowBuild includes [erasedLowWork]
#guard_full_output_values build_application_round_trip includes [RegistrationNativeRawAdapter.application_bytes]
#guard_full_output_values erased_low_build_step includes [typedRetainedWork, erasedBuild]
#guard_full_output_values low_build_payload_masked includes [build_payload_erased_masked, build_application_round_trip]
#guard_full_output_values build_word_compiled_stamped includes [v_all_compiled_stamped]
#guard_full_output_values build_step_stamped includes [build_word_compiled_stamped, low_build_payload_masked]
#guard_full_output_values build_step_known_event includes [build_step_stamped]
#guard_full_output_values build_step includes [build_step_stamped]
#guard_full_output_values initial_build_step_stamped includes [build_step_stamped]
#guard_full_output_values initial_build_step includes [build_step]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_build_step_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms initial_build_step_stamped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_build_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms initial_build_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_step_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms build_step_stamped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_step_known_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms build_step_known_event
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms build_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_word_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms build_word_compiled_stamped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_build_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms low_build_payload_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.buildLowQuery' depends on axioms: [propext] -/
#guard_msgs in
#print axioms buildLowQuery
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.buildWordWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms buildWordWork
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedLowBuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms erasedLowBuild
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_application_round_trip' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms build_application_round_trip
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_low_build_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms erased_low_build_step
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
