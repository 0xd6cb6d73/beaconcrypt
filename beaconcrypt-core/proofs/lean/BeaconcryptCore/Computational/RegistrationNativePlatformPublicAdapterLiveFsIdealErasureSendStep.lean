-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureSendRouting
/-! Masked send steps at the original low and VSpec boundaries, with a fixed reply carrier. -/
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

open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VQuery VSpec)

/-- The original public Slice query or original refused query represents every finite byte payload. -/
noncomputable def sendLowQuery (target : SendTarget) (plaintext : Pqxdh.Bytes) :
    RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain :=
  if bounded : plaintext.length ≤ Usize.max then
    match target with
    | .server keyId => .inl (.inr (.serverSend keyId
        (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded)))
    | .beacon owner => .inl (.inr (.beaconSend owner
        (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded)))
  else match target with
    | .server keyId => .inr (.serverSend keyId plaintext bounded)
    | .beacon owner => .inr (.beaconSend owner plaintext bounded)

/-- The original native send command for the same destination. -/
def recordSendNative : SendTarget → Pqxdh.Bytes → RegistrationNativeInterface.Spec.Domain
  | .server keyId, plaintext => .inr (.serverSend keyId plaintext)
  | .beacon owner, plaintext => .inr (.beaconSend owner plaintext)

/-- Public and refused representations have exactly the original native command, including oversized payloads. -/
theorem send_low_native (target : SendTarget) (plaintext : Pqxdh.Bytes) :
    RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery (sendLowQuery target plaintext) =
      recordSendNative target plaintext := by
  unfold sendLowQuery
  split <;> cases target <;>
    simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore,
      RegistrationNativePlatformPublicAdapterInterface.nativeCommand, recordSendNative,
      RegistrationNativePlatformPublicAdapterSendRepresentability.slice_bytes]

/-- The actual low model is kept in its fixed encrypted reply and ordered-observation carrier. -/
noncomputable def erasedLowSend {K S : Type} (keep : Pqxdh.Bytes → K)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (handler : QueryImpl (ErasedKnownSpec K) (StateT S ProbComp))
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex parsed : Nat)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (target : SendTarget) (plaintext : Pqxdh.Bytes)
    (before : SlotViewType n source P KemSK) (replay : S) :
    ProbComp (((Option RawCtxSourceSend.Encrypted ×
      List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)) ×
        SlotViewType n source P KemSK) × S) :=
  if bounded : plaintext.length ≤ Usize.max then
    match target with
    | .server keyId => erasedLowWork keep handler cfg rootIndex world stop direction position parsed before replay
        (.inl (.inr (.serverSend keyId (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded))))
    | .beacon owner => erasedLowWork keep handler cfg rootIndex world stop direction position parsed before replay
        (.inl (.inr (.beaconSend owner (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded))))
  else match target with
    | .server keyId => erasedLowWork keep handler cfg rootIndex world stop direction position parsed before replay
        (.inr (.serverSend keyId plaintext bounded))
    | .beacon owner => erasedLowWork keep handler cfg rootIndex world stop direction position parsed before replay
        (.inr (.beaconSend owner plaintext bounded))

/-- The actual low adapter merely reassociates the same typed send result and reached state. -/
theorem erased_low_send_typed {K S : Type} (keep : Pqxdh.Bytes → K)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (handler : QueryImpl (ErasedKnownSpec K) (StateT S ProbComp))
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex parsed : Nat)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (target : SendTarget) (plaintext : Pqxdh.Bytes)
    (before : SlotViewType n source P KemSK) (replay : S) :
    erasedLowSend keep handler cfg rootIndex parsed world stop direction position target plaintext before replay =
      (fun result => (((result.1.1, result.1.2.1), result.1.2.2), result.2)) <$>
        erasedTypedSend keep handler cfg rootIndex
          (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
            (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept
              (.inl (.inl (parsed, sendLowQuery target plaintext))))
          world stop direction position target plaintext ([], before) replay := by
  cases target with
  | server keyId =>
      by_cases bounded : plaintext.length ≤ Usize.max
      · simp only [erasedLowSend, sendLowQuery]
        simp [bounded]
        change (fun result => (((result.1.1, result.1.2.1), result.1.2.2), result.2)) <$>
            erasedTypedSend keep handler cfg rootIndex (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
              (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, (.inl (.inr (.serverSend keyId (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded))))))))
              world stop direction position (.server keyId) (TranscriptAuthParts.absSlice (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded)) ([], before) replay =
          (fun result => (((result.1.1, result.1.2.1), result.1.2.2), result.2)) <$>
            erasedTypedSend keep handler cfg rootIndex (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
              (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, (.inl (.inr (.serverSend keyId (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded))))))))
              world stop direction position (.server keyId) plaintext ([], before) replay
        rw [RegistrationNativePlatformPublicAdapterSendRepresentability.slice_bytes]
      · simp only [erasedLowSend, sendLowQuery]
        simp [bounded]
        change (fun result => (((result.1.1, result.1.2.1), result.1.2.2), result.2)) <$>
            erasedTypedSend keep handler cfg rootIndex (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
              (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, (.inr (.serverSend keyId plaintext bounded))))))
              world stop direction position (.server keyId) plaintext ([], before) replay =
          (fun result => (((result.1.1, result.1.2.1), result.1.2.2), result.2)) <$>
            erasedTypedSend keep handler cfg rootIndex (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
              (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, (.inr (.serverSend keyId plaintext bounded))))))
              world stop direction position (.server keyId) plaintext ([], before) replay
        rfl
  | beacon owner =>
      by_cases bounded : plaintext.length ≤ Usize.max
      · simp only [erasedLowSend, sendLowQuery]
        simp [bounded]
        change (fun result => (((result.1.1, result.1.2.1), result.1.2.2), result.2)) <$>
            erasedTypedSend keep handler cfg rootIndex (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
              (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, (.inl (.inr (.beaconSend owner (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded))))))))
              world stop direction position (.beacon owner) (TranscriptAuthParts.absSlice (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded)) ([], before) replay =
          (fun result => (((result.1.1, result.1.2.1), result.1.2.2), result.2)) <$>
            erasedTypedSend keep handler cfg rootIndex (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
              (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, (.inl (.inr (.beaconSend owner (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded))))))))
              world stop direction position (.beacon owner) plaintext ([], before) replay
        rw [RegistrationNativePlatformPublicAdapterSendRepresentability.slice_bytes]
      · simp only [erasedLowSend, sendLowQuery]
        simp [bounded]
        change (fun result => (((result.1.1, result.1.2.1), result.1.2.2), result.2)) <$>
            erasedTypedSend keep handler cfg rootIndex (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
              (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, (.inr (.beaconSend owner plaintext bounded))))))
              world stop direction position (.beacon owner) plaintext ([], before) replay =
          (fun result => (((result.1.1, result.1.2.1), result.1.2.2), result.2)) <$>
            erasedTypedSend keep handler cfg rootIndex (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
              (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, (.inr (.beaconSend owner plaintext bounded))))))
              world stop direction position (.beacon owner) plaintext ([], before) replay
        rfl

/-- The complete original low send retains the masked payload law, independent of its public/refused representation. -/
theorem low_send_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex parsed : Nat) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (target : SendTarget) (left right : Pqxdh.Bytes) (same : keep left = keep right)
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskStampedOutcome <$>
      erasedLowSend keep (erasedStampedKnownReduction keep (pairKnownSeen stamp) decode crypto) cfg rootIndex parsed
        world stop direction position target left beforeWord (next, (counter, false), before.1, receiveView keep before.2) =ᵈ
    maskStampedOutcome <$>
      erasedLowSend keep (erasedStampedKnownReduction keep (pairKnownSeen stamp) decode crypto) cfg rootIndex parsed
        world stop direction position target right beforeWord (next, (counter, false), before.1, receiveView keep before.2) := by
  rw [erased_low_send_typed, erased_low_send_typed]
  let wrap : (Option RawCtxSourceSend.Encrypted × ObservedViewType n source P KemSK) →
      ((Option RawCtxSourceSend.Encrypted × List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)) ×
        SlotViewType n source P KemSK) := fun result => ((result.1, result.2.1), result.2.2)
  let exposed (plaintext : Pqxdh.Bytes) := RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
    (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, sendLowQuery target plaintext)))
  have law := (typed_send_payload_masked keep stamp respects cfg rootIndex (exposed left) (exposed right) decode crypto world stop direction position
    fits target left right same ([], beforeWord) next counter before).map (Option.map (Prod.map wrap id))
  simp only [Functor.map_map, maskStampedOutcome, maskKnownSeen_map, Prod.map, wrap, id_eq] at law ⊢
  exact law

/-- The actual public or refused Word query, retaining its fixed encrypted reply and observations. -/
noncomputable def sendWordWork
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex parsed : Nat)
    (session : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (target : SendTarget) (plaintext : Pqxdh.Bytes) :
    ServiceM n source P KemSK
      (Option RawCtxSourceSend.Encrypted × List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)) :=
  if bounded : plaintext.length ≤ Usize.max then
    match target with
    | .server keyId => wordQueries cfg rootIndex session (.low parsed
        (.inl (.inr (.serverSend keyId (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded)))))
    | .beacon owner => wordQueries cfg rootIndex session (.low parsed
        (.inl (.inr (.beaconSend owner (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded)))))
  else match target with
    | .server keyId => wordQueries cfg rootIndex session (.low parsed (.inr (.serverSend keyId plaintext bounded)))
    | .beacon owner => wordQueries cfg rootIndex session (.low parsed (.inr (.beaconSend owner plaintext bounded)))

/-- Both original compilers preserve the full fixed-carrier Word send, approved stamp and projected replay. -/
theorem send_word_compiled_stamped {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex parsed : Nat)
    (session : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (target : SendTarget) (plaintext : Pqxdh.Bytes) (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((sendWordWork cfg rootIndex parsed session target plaintext).run before))).run (next, replay) =
    erasedLowSend keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex parsed world stop direction position
      target plaintext (slotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  cases target with
  | server keyId =>
      by_cases bounded : plaintext.length ≤ Usize.max
      · have law := v_all_compiled_stamped keep stamp respects cfg rootIndex session direction position fits decode crypto
          world stop (.low parsed (.inl (.inr (.serverSend keyId (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded))))) before next replay
        simp only [sendWordWork, erasedLowSend]
        simp [bounded]
        convert law using 1
        rfl
      · have law := v_all_compiled_stamped keep stamp respects cfg rootIndex session direction position fits decode crypto
          world stop (.low parsed (.inr (.serverSend keyId plaintext bounded))) before next replay
        simp only [sendWordWork, erasedLowSend]
        simp [bounded]
        convert law using 1
        rfl
  | beacon owner =>
      by_cases bounded : plaintext.length ≤ Usize.max
      · have law := v_all_compiled_stamped keep stamp respects cfg rootIndex session direction position fits decode crypto
          world stop (.low parsed (.inl (.inr (.beaconSend owner (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded))))) before next replay
        simp only [sendWordWork, erasedLowSend]
        simp [bounded]
        convert law using 1
        rfl
      · have law := v_all_compiled_stamped keep stamp respects cfg rootIndex session direction position fits decode crypto
          world stop (.low parsed (.inr (.beaconSend owner plaintext bounded))) before next replay
        simp only [sendWordWork, erasedLowSend]
        simp [bounded]
        convert law using 1
        rfl

/-- From projection-equal entering states, both payloads have the same complete masked Word law. -/
theorem send_step_stamped {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex parsed : Nat)
    (session : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (target : SendTarget) (left right : Pqxdh.Bytes) (payload : keep left = keep right)
    (before after : State n source P KemSK) (nextLeft nextRight : Nat) (counterLeft counterRight : C)
    (leftReplay rightReplay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (same : stampedStateProjection keep direction position (before, nextLeft, counterLeft, leftReplay) =
      stampedStateProjection keep direction position (after, nextRight, counterRight, rightReplay)) :
    maskStampedOutcome <$>
      (Prod.map (Prod.map id (slotView direction position))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position)
            ((sendWordWork cfg rootIndex parsed session target left).run before))).run
          (nextLeft, (counterLeft, false), leftReplay)) =ᵈ
    maskStampedOutcome <$>
      (Prod.map (Prod.map id (slotView direction position))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position)
            ((sendWordWork cfg rootIndex parsed session target right).run after))).run
          (nextRight, (counterRight, false), rightReplay)) := by
  rw [send_word_compiled_stamped keep (pairKnownSeen stamp) (pairKnownSeen_class stamp respects)
      cfg rootIndex parsed session decode crypto world stop direction position fits,
    send_word_compiled_stamped keep (pairKnownSeen stamp) (pairKnownSeen_class stamp respects)
      cfg rootIndex parsed session decode crypto world stop direction position fits]
  simp only [stampedStateProjection, Prod.mk.injEq] at same
  rcases same with ⟨wordSame, nextSame, counterSame, reductionSame, receiveSame⟩
  rw [← wordSame, ← nextSame, ← counterSame, ← reductionSame, ← receiveSame]
  exact low_send_payload_masked keep stamp respects cfg rootIndex parsed decode crypto world stop direction position fits
    target left right payload (slotView direction position before) nextLeft counterLeft leftReplay

/-- The actual known-key mask event has the same law on both payload executions. -/
theorem send_step_known_event {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex parsed : Nat)
    (session : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (target : SendTarget) (left right : Pqxdh.Bytes) (payload : keep left = keep right)
    (before after : State n source P KemSK) (nextLeft nextRight : Nat) (counterLeft counterRight : C)
    (leftReplay rightReplay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (same : stampedStateProjection keep direction position (before, nextLeft, counterLeft, leftReplay) =
      stampedStateProjection keep direction position (after, nextRight, counterRight, rightReplay)) :
    (fun result => result.2.2.1.2) <$>
      (simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((sendWordWork cfg rootIndex parsed session target left).run before))).run
        (nextLeft, (counterLeft, false), leftReplay) =ᵈ
    (fun result => result.2.2.1.2) <$>
      (simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((sendWordWork cfg rootIndex parsed session target right).run after))).run
        (nextRight, (counterRight, false), rightReplay) := by
  have law := (send_step_stamped keep stamp respects cfg rootIndex parsed session decode crypto world stop direction position fits
    target left right payload before after nextLeft nextRight counterLeft counterRight leftReplay rightReplay same).map Option.isNone
  simpa only [Functor.map_map, maskStampedOutcome, maskKnownSeen_isNone, Prod.map, id_eq] using law

/-- Forget the trivial approved stamp and its observer coordinate after applying the query-local mask. -/
def forgetUnitStamp {A K : Type} :
    Option (A × (Nat × ((Unit × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReplayView K)))) →
      Option (A × (Nat × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReplayView K))) :=
  Option.map (fun result => (result.1, result.2.1, result.2.2.2))

/-- The plain send step forgets the trivial stamp while retaining the same observable known-key mask. -/
theorem send_step {K : Type} (keep : Pqxdh.Bytes → K)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex parsed : Nat)
    (session : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (target : SendTarget) (left right : Pqxdh.Bytes) (payload : keep left = keep right)
    (before after : State n source P KemSK) (nextLeft nextRight : Nat)
    (leftReplay rightReplay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (same : stateProjection keep direction position (before, nextLeft, leftReplay) =
      stateProjection keep direction position (after, nextRight, rightReplay)) :
    forgetUnitStamp <$> (maskStampedOutcome <$>
      (Prod.map (Prod.map id (slotView direction position))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction (pairKnownSeen (fun _ (_ : Unit) => ())) decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position)
            ((sendWordWork cfg rootIndex parsed session target left).run before))).run
          (nextLeft, ((), false), leftReplay))) =ᵈ
    forgetUnitStamp <$> (maskStampedOutcome <$>
      (Prod.map (Prod.map id (slotView direction position))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction (pairKnownSeen (fun _ (_ : Unit) => ())) decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position)
            ((sendWordWork cfg rootIndex parsed session target right).run after))).run
          (nextRight, ((), false), rightReplay))) := by
  have respects : ClassDependent (fun _ (_ : Unit) => ()) := by
    intro _ _ _ _
    rfl
  have seeded : stampedStateProjection keep direction position (before, nextLeft, (), leftReplay) =
      stampedStateProjection keep direction position (after, nextRight, (), rightReplay) := by
    simpa [stateProjection, stampedStateProjection, Prod.mk.injEq] using same
  exact (send_step_stamped keep _ respects cfg rootIndex parsed session decode crypto world stop direction position fits
    target left right payload before after nextLeft nextRight () () leftReplay rightReplay seeded).map forgetUnitStamp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sendLowQuery' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sendLowQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordSendNative' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordSendNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.send_low_native' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.send_low_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedLowSend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedLowSend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_low_send_typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_low_send_typed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_send_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_send_payload_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sendWordWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sendWordWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.send_word_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.send_word_compiled_stamped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.send_step_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.send_step_stamped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.send_step_known_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.send_step_known_event

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.forgetUnitStamp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.forgetUnitStamp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.send_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.send_step

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.send_low_native includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterSendRepresentability.slice_bytes]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_low_send_typed includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterSendRepresentability.slice_bytes]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_send_payload_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_send_payload_masked]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.send_word_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.v_all_compiled_stamped]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.send_step_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.send_word_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_send_payload_masked,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pairKnownSeen_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.send_step_known_event includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.send_step_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskKnownSeen_isNone]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.send_step includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.send_step_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
