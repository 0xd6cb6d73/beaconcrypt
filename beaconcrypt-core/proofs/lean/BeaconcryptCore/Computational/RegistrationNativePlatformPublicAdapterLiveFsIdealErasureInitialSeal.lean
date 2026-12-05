-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureInitialFields
/-! The actual initial seal continuation crosses the original selected/known query erasure. Only a selected constructor maps its entire supplied plaintext through keep; known constructors retain raw bytes even when key bytes alias. W1 fields determine the unchanged writer continuation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The selected material maps only the whole supplied plaintext; every known plaintext remains literal. -/
def materialPlaintextView {K : Type} (keep : Pqxdh.Bytes → K) : RawCtxSelectedMessageKey.Slot → Pqxdh.Bytes → Pqxdh.Bytes ⊕ K
  | .hidden _, plaintext => .inr (keep plaintext)
  | .known _, plaintext => .inl plaintext

/-- All actual public seal coordinates and the original material constructor survive the named W1 view. -/
theorem initial_seal_coordinates {Kernel L : Type} (project : Slice U8 → L)
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (same : initialPendingView project left = initialPendingView project right) :
    (left.material, RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context left) =
      (right.material, RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context right) := by
  simp only [initialPendingView, serverRecordView, frameContextView, Prod.mk.injEq] at same
  rcases same with ⟨⟨_candidate, _binding, _application⟩, _kernel,
    ⟨_plaintext, _header, associated, _target, sender, _encoding⟩, _logical, sequence, material⟩
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context,
    associated, sender, sequence, material]

/-- The literal original seal call agrees after exactly the existing selected query erasure. -/
theorem material_sealing_erased {K : Type} (keep : Pqxdh.Bytes → K)
    (decode : RawDecoder) (material : RawCtxSelectedMessageKey.Slot) (context : CtxRecordContext)
    (left right : Pqxdh.Bytes)
    (same : materialPlaintextView keep material left = materialPlaintextView keep material right) :
    simulateQ (retainedKnownQuery keep) (Material.sealingCall decode material context left) =
      simulateQ (retainedKnownQuery keep) (Material.sealingCall decode material context right) := by
  cases material with
  | hidden nonce =>
    have bytes : keep left = keep right := Sum.inr.inj same
    simp only [Material.sealingCall, simulateQ_spec_query, retainedKnownQuery, inputView]
    let query : K → OracleComp (ErasedKnownSpec K) (Option CtxRomRecord) := fun kept =>
      (ErasedKnownSpec K).query (.inl (.inl (.inr (.inr (nonce, context, kept)))))
    exact congrArg query bytes
  | known value =>
    have bytes : left = right := Sum.inl.inj same
    rw [bytes]

/-- The actual returned-tag accounting and every other full reached coordinate agree after that same query erasure. -/
theorem record_seal_erased_congr {K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (decode : RawDecoder)
    (material : RawCtxSelectedMessageKey.Slot) (context : CtxRecordContext) (left right : Pqxdh.Bytes)
    (same : materialPlaintextView keep material left = materialPlaintextView keep material right)
    (before : SlotViewType n source P KemSK) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (erasedRecordSealWord (source := source) decode material context left before)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (erasedRecordSealWord (source := source) decode material context right before)) := by
  unfold erasedRecordSealWord
  simp only [simulateQ_bind, simulateQ_pure, evaluate_ctx]
  rw [material_sealing_erased keep decode material context left right same]

/-- The complete original initial seal/writer suffix factors through W1 fields and the exact selected-or-known whole input view. -/
theorem initial_sealing_erased_congr {K Kernel : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left =
      initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) right)
    (leftPlain rightPlain : Slice U8)
    (plaintext : materialPlaintextView keep left.material (TranscriptAuthParts.absSlice leftPlain) =
      materialPlaintextView keep right.material (TranscriptAuthParts.absSlice rightPlain))
    (before : SlotViewType n source P KemSK) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (erasedInitialSealing (source := source) decode writer left leftPlain before)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (erasedInitialSealing (source := source) decode writer right rightPlain before)) := by
  have coordinates := initial_seal_coordinates (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left right fields
  have material : left.material = right.material := congrArg Prod.fst coordinates
  have context : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context left =
      RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context right := congrArg Prod.snd coordinates
  have sameSeal := record_seal_erased_congr keep kdf world stop direction position decode left.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context left)
    (TranscriptAuthParts.absSlice leftPlain) (TranscriptAuthParts.absSlice rightPlain)
    (by simpa only [material] using plaintext) before
  rw [material, context] at sameSeal
  unfold erasedInitialSealing
  simp only [simulateQ_bind]
  rw [material, context, sameSeal]
  apply bind_congr
  intro sealed
  cases sealed.1 with
  | none => rfl
  | some record =>
    change simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (Prod.map some id <$> erasedFirstRecordProgram (source := source) writer left record
        (recordViewedMarker (source := source) .hash (recordViewedMarker (source := source) .seal sealed.2)))) =
      simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
        (Prod.map some id <$> erasedFirstRecordProgram (source := source) writer right record
          (recordViewedMarker (source := source) .hash (recordViewedMarker (source := source) .seal sealed.2))))
    rw [erased_initial_record_program_congr keep direction position fits writer left right fields record]

/-- This is the joint law of the actual original suffix from equal entering full views, before random/stamped interpretation. -/
theorem initial_sealing_erased_joint_congr {K Kernel : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left =
      initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) right)
    (leftPlain rightPlain : Slice U8)
    (plaintext : materialPlaintextView keep left.material (TranscriptAuthParts.absSlice leftPlain) =
      materialPlaintextView keep right.material (TranscriptAuthParts.absSlice rightPlain))
    (before after : State n source P KemSK)
    (entering : slotView direction position before = slotView direction position after) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (Prod.map id (slotView direction position) <$> (Initial.wordSealing decode writer left leftPlain).run before)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (Prod.map id (slotView direction position) <$> (Initial.wordSealing decode writer right rightPlain).run after)) := by
  rw [initial_sealing_view, initial_sealing_view, entering]
  exact initial_sealing_erased_congr keep kdf world stop direction position fits decode writer
    left right fields leftPlain rightPlain plaintext _

/-- Actual selected and known seal calls issue no selected raw-opening query. -/
theorem material_sealing_queries (decode : RawDecoder) (material : RawCtxSelectedMessageKey.Slot)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) :
    (simulateQ ctxQueries (Material.sealingCall decode material context plaintext)).AllQueriesSatisfy RetainedServiceQuery := by
  cases material <;> simp only [Material.sealingCall, Known.sealCall, simulateQ_spec_query, ctxQueries,
    allQueriesSatisfy_query_iff, RetainedServiceQuery, RetainedKnownQuery]

/-- The original shared writer program forwards only its original probabilistic draws. -/
theorem first_record_program_queries {Kernel : Type}
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (record : CtxRomRecord) (before : SlotViewType n source P KemSK) :
    (erasedFirstRecordProgram (source := source) writer value record before).AllQueriesSatisfy RetainedServiceQuery := by
  simpa only [erasedFirstRecordProgram, finish_queries_map_iff] using
    finish_coin_queries ((RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program
      (Initial.platformWriter writer) value record).run (viewedPlatform (source := source) before, false))

/-- All complete original seal/writer branches supply their own compiler restriction internally. -/
theorem erased_initial_sealing_queries {Kernel : Type} (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (plaintext : Slice U8) (before : SlotViewType n source P KemSK) :
    (erasedInitialSealing (source := source) decode writer value plaintext before).AllQueriesSatisfy RetainedServiceQuery := by
  unfold erasedInitialSealing
  apply allQueriesSatisfy_bind
  · unfold erasedRecordSealWord
    exact allQueriesSatisfy_bind (material_sealing_queries decode value.material
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
      (TranscriptAuthParts.absSlice plaintext)) (fun _ => allQueriesSatisfy_pure _ _)
  · intro sealed
    cases sealed.1 with
    | none => exact allQueriesSatisfy_pure _ _
    | some record =>
      simpa only [finish_queries_map_iff] using first_record_program_queries (source := source) writer value record
        (recordViewedMarker (source := source) .hash (recordViewedMarker (source := source) .seal sealed.2))

/-- The SAME original source computation inherits this internally proved query property through its exact free equality. -/
theorem actual_initial_sealing_queries {Kernel : Type} (direction : Direction) (position : Nat) (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (plaintext : Slice U8) (before : State n source P KemSK) :
    ((Initial.wordSealing decode writer value plaintext).run before).AllQueriesSatisfy RetainedServiceQuery := by
  have mapped : (Prod.map id (slotView direction position) <$>
      (Initial.wordSealing decode writer value plaintext).run before).AllQueriesSatisfy RetainedServiceQuery := by
    rw [initial_sealing_view]
    exact erased_initial_sealing_queries (source := source) decode writer value plaintext _
  exact (finish_queries_map_iff RetainedServiceQuery _ _).mp mapped

/-- The complete original initial seal/writer suffix crosses the actual random compiler with its full joint result. -/
theorem initial_sealing_compiled {K Kernel : Type} (keep : Pqxdh.Bytes → K)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (plaintext : Slice U8) (before : State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Initial.wordSealing decode writer value plaintext).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        (erasedInitialSealing (source := source) decode writer value plaintext (slotView direction position before))))).run
      (next, replay.1, receiveView keep replay.2) :=
  finish_prefix_compiled keep fits decode crypto kdf world stop _ _ _
    (initial_sealing_view direction position decode writer value plaintext before)
    (actual_initial_sealing_queries direction position decode writer value plaintext before) (next, replay)

/-- The same complete original suffix retains the approved class stamp and both actual counters. -/
theorem initial_sealing_compiled_stamped {K Kernel C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (plaintext : Slice U8) (before : State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Initial.wordSealing decode writer value plaintext).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        (erasedInitialSealing (source := source) decode writer value plaintext (slotView direction position before))))).run
      (next, replay.1, replay.2.1, receiveView keep replay.2.2) :=
  finish_prefix_compiled_stamped keep fits stamp respects decode crypto kdf world stop _ _ _
    (initial_sealing_view direction position decode writer value plaintext before)
    (actual_initial_sealing_queries direction position decode writer value plaintext before) (next, replay)

#guard_full_output_values initial_sealing_compiled includes [finish_prefix_compiled, actual_initial_sealing_queries, initial_sealing_view]
#guard_full_output_values initial_sealing_compiled_stamped includes [finish_prefix_compiled_stamped, actual_initial_sealing_queries, initial_sealing_view]
#guard_full_output_values initial_sealing_erased_congr includes [initial_seal_coordinates, record_seal_erased_congr, erased_initial_record_program_congr]
#guard_full_output_values initial_sealing_erased_joint_congr includes [initial_sealing_view, initial_sealing_erased_congr]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.material_sealing_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.material_sealing_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_record_program_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_record_program_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_initial_sealing_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_initial_sealing_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_initial_sealing_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_initial_sealing_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_compiled_stamped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.materialPlaintextView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.materialPlaintextView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_seal_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_seal_coordinates

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.material_sealing_erased' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.material_sealing_erased

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_seal_erased_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_seal_erased_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_erased_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_erased_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_erased_joint_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_erased_joint_congr
