-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureBuildWriter
/-! The original initial record conversion and opaque-kernel writer continuation factor through the named W1 whole-plaintext views. The complete actual seal/writer suffix retains its literal seal request, original returned-tag metadata, markers, reply and entire reached platform/Word view; compiler erasure is composed separately. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Fits supplies exactly both whole-plaintext lengths retained by the actual AEAD continuation. -/
theorem aead_length_of_fits {K : Type} (keep : Pqxdh.Bytes → K)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (left right : registration.ServerRecordAead)
    (same : recordAeadView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left =
      recordAeadView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) right) :
    recordAeadView core.slice.Slice.len left = recordAeadView core.slice.Slice.len right := by
  simp only [recordAeadView, serverRecordView, sendSealView, frameContextView, Prod.mk.injEq] at same ⊢
  rcases same with ⟨⟨candidate, binding, application⟩,
    advanced, ⟨plaintext, header, associated, target, sender, encoding⟩, logical, sequence, material⟩
  exact ⟨⟨candidate, binding, fits_slice_len keep fits _ _ application⟩,
    advanced, ⟨fits_slice_len keep fits _ _ plaintext, header, associated, target, sender, encoding⟩,
    logical, sequence, material⟩

/-- Consuming the same original returned record preserves every retained field at the real writer boundary. -/
theorem aead_record_write_view {L : Type} (project : Slice U8 → L)
    (left right : registration.ServerRecordAead)
    (same : recordAeadView project left = recordAeadView project right)
    (ciphertext : Slice U8) (tag : Std.Array U8 16#usize) (commitment : Std.Array U8 64#usize) :
    recordWriteView project ⟨left.state, ⟨left.pending.seal, ciphertext, tag, commitment⟩⟩ =
      recordWriteView project ⟨right.state, ⟨right.pending.seal, ciphertext, tag, commitment⟩⟩ := by
  exact congrArg (fun fields => (fields.1, fields.2, ciphertext, tag, commitment)) same

/-- Every representation and Rust branch uses the same original writer computation from the two length views. -/
theorem from_record_length_congr {m : Type → Type} [Monad m] [LawfulMonad m]
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (left right : registration.ServerRecordAead)
    (same : recordAeadView core.slice.Slice.len left = recordAeadView core.slice.Slice.len right)
    (record : CtxRomRecord) :
    RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord writer left record =
      RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord writer right record := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord
  cases converted : RegistrationRecordPrimitives.sealedBytes (some (record.body, record.tag)) with
  | none =>
    have candidate : left.state.candidate = right.state.candidate :=
      congrArg (fun fields => fields.1.1) same
    simp only [candidate]
  | some pair =>
    exact from_write_length_congr writer _ _
      (aead_record_write_view core.slice.Slice.len left right same _ _ _)

/-- The approved W1 whole-plaintext view determines the entire original record conversion and writer. -/
theorem from_record_fits_congr {m : Type → Type} [Monad m] [LawfulMonad m] {K : Type}
    (keep : Pqxdh.Bytes → K) {direction : Direction} {position : Nat}
    (fits : Fits keep direction position)
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (left right : registration.ServerRecordAead)
    (same : recordAeadView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left =
      recordAeadView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) right) (record : CtxRomRecord) :
    RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord writer left record =
      RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord writer right record :=
  from_record_length_congr writer left right (aead_length_of_fits keep fits left right same) record

/-- The actual consumed-material placeholder retains precisely the original Pending field view. -/
theorem initial_post_view {Kernel L : Type} (project : Slice U8 → L)
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (same : initialPendingView project left = initialPendingView project right)
    (placeholder : ratchet.RatchetMaterial) :
    recordAeadView project
      ((RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.post left).pending placeholder) =
    recordAeadView project
      ((RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.post right).pending placeholder) := by
  simp only [initialPendingView, serverRecordView, frameContextView, Prod.mk.injEq] at same
  rcases same with ⟨⟨candidate, binding, application⟩, _kernel,
    ⟨plaintext, header, associated, target, sender, encoding⟩, logical, sequence, _material⟩
  simp only [recordAeadView, serverRecordView, sendSealView, frameContextView,
    RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.post,
    RegistrationNativePlatformPublicAdapterInitialPayloadCtx.Post.pending, candidate, binding, application,
    plaintext, header, associated, target, sender, encoding, logical, sequence]

/-- Opaque kernel restoration and the complete original shared writer program depend only on the approved W1 view. -/
theorem initial_record_program_fits_congr {m : Type → Type} [Monad m] [LawfulMonad m] {K Kernel : Type}
    (keep : Pqxdh.Bytes → K) {direction : Direction} {position : Nat}
    (fits : Fits keep direction position)
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (same : initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left =
      initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) right) (record : CtxRomRecord) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program writer left record =
      RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program writer right record := by
  have kernel : left.kernel = right.kernel := congrArg (fun fields => fields.2.1) same
  unfold RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program
  rw [kernel]
  apply congrArg (Functor.map _)
  exact from_record_fits_congr keep fits writer _ _
    (initial_post_view _ left right same _) record

/-- The same whole Pending view determines the entire viewed writer action and its actual reached P. -/
theorem erased_initial_record_program_congr {K Kernel : Type} (keep : Pqxdh.Bytes → K)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (same : initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left =
      initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) right) (record : CtxRomRecord) :
    erasedFirstRecordProgram (n := n) (source := source) (KemSK := KemSK) writer left record =
      erasedFirstRecordProgram (source := source) writer right record := by
  have work := initial_record_program_fits_congr keep fits (Initial.platformWriter writer) left right same record
  exact congrArg (fun action : StateT (P × Bool) ProbComp _ =>
    fun before : SlotViewType n source P KemSK =>
      (fun result => finishViewedWriter (source := source) result before) <$>
        simulateQ ctxQueries (simulateQ Known.coin (action.run (viewedPlatform before, false)))) work

/-- The actual complete first-record writer has a joint congruence with no platform or history certificate. -/
theorem initial_record_program_joint_congr {K Kernel : Type} (keep : Pqxdh.Bytes → K)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (same : initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left =
      initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) right)
    (record : CtxRomRecord) (before after : State n source P KemSK)
    (entering : slotView direction position before = slotView direction position after) :
    Prod.map id (slotView direction position) <$>
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program (Initial.wordWriter writer) left record).run before =
    Prod.map id (slotView direction position) <$>
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program (Initial.wordWriter writer) right record).run after := by
  rw [first_record_program_view, first_record_program_view, entering,
    erased_initial_record_program_congr keep direction position fits writer left right same record]

/-- Actual seal metadata changes only the retained physical primitive state at its original returned-tag address. -/
def afterViewedRecordSeal (material : RawCtxSelectedMessageKey.Slot) (context : CtxRecordContext)
    (record : CtxRomRecord) (before : SlotViewType n source P KemSK) : SlotViewType n source P KemSK :=
  let server := before.1.1.1
  let reached := { server with world := { server.world with
    world := afterRecordSeal material context record server.world.world } }
  ((replaceViewedServer (source := source) reached before.1.1, before.1.2.1, before.1.2.2), before.2)

/-- The actual returned-tag update uses this same current physical table and leaves saved snapshots on their own tables. -/
theorem after_record_seal_view (direction : Direction) (position : Nat)
    (material : RawCtxSelectedMessageKey.Slot) (context : CtxRecordContext) (record : CtxRomRecord)
    (before : State n source P KemSK) :
    slotView direction position (replaceRecord
      (afterRecordSeal material context record before.1.1.server.world.world) before) =
      afterViewedRecordSeal (source := source) material context record (slotView direction position before) := rfl

/-- The same actual selected or known seal request retains its reply and exact returned-tag metadata. -/
noncomputable def erasedRecordSealWord (decode : AdaptiveCtxReceive.RawDecoder)
    (material : RawCtxSelectedMessageKey.Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) :=
  fun before : SlotViewType n source P KemSK => do
    let reply ← simulateQ ctxQueries (Material.sealingCall decode material context plaintext)
    pure (reply, match reply with
      | none => before
      | some record => afterViewedRecordSeal (source := source) material context record before)

/-- Actual record sealing has one joint full-view computation with no source or owner-table premise. -/
theorem record_seal_word_view (direction : Direction) (position : Nat)
    (decode : AdaptiveCtxReceive.RawDecoder) (material : RawCtxSelectedMessageKey.Slot)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (recordSealWord decode material context plaintext).run before =
      erasedRecordSealWord (source := source) decode material context plaintext (slotView direction position before) := by
  rw [recordSealWord, world_work_run]
  simp only [recordSealWorld, StateT.run, map_bind, map_pure, erasedRecordSealWord]
  apply bind_congr
  intro reply
  cases reply <;> rfl

/-- Preserve the actual seal, chronological markers and complete original writer continuation in one viewed computation. -/
noncomputable def erasedInitialSealing {Kernel : Type} (decode : AdaptiveCtxReceive.RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (plaintext : Slice U8) := fun before : SlotViewType n source P KemSK => do
  let sealed ← erasedRecordSealWord (source := source) decode value.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
    (TranscriptAuthParts.absSlice plaintext) before
  match sealed.1 with
  | none => pure (none, sealed.2)
  | some record =>
    Prod.map some id <$> (erasedFirstRecordProgram (source := source) writer value record
      (recordViewedMarker (source := source) .hash (recordViewedMarker (source := source) .seal sealed.2)))

/-- The complete original initial seal/writer suffix jointly preserves its reply, markers, P and reached state. -/
theorem initial_sealing_view {Kernel : Type} (direction : Direction) (position : Nat)
    (decode : AdaptiveCtxReceive.RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (plaintext : Slice U8) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (Initial.wordSealing decode writer value plaintext).run before =
      erasedInitialSealing (source := source) decode writer value plaintext (slotView direction position before) := by
  unfold Initial.wordSealing erasedInitialSealing
  rw [← record_seal_word_view direction position decode value.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
    (TranscriptAuthParts.absSlice plaintext) before]
  simp only [StateT.run_bind, map_bind, bind_map_left]
  apply bind_congr
  intro sealed
  rcases sealed with ⟨reply, reached⟩
  cases reply with
  | none => rfl
  | some record =>
    have marker_run (kind : RegistrationWorldAgreement.RecordCall) (current : State n source P KemSK) :
        (recordKind kind false).run current = pure ((), recordKindState kind false current) := rfl
    simp only [StateT.run_bind, marker_run, pure_bind, StateT.run_map, Functor.map_map]
    have step := first_record_program_view direction position writer value record
      (recordKindState .hash false (recordKindState .seal false reached))
    have mapped := congrArg (Functor.map (Prod.map some id)) step
    simp only [Functor.map_map, record_marker_view] at mapped
    convert mapped using 1 <;> rfl

#guard_full_output_values from_record_fits_congr includes [aead_length_of_fits, from_record_length_congr]
#guard_full_output_values initial_record_program_fits_congr includes [from_record_fits_congr, initial_post_view]
#guard_full_output_values initial_record_program_joint_congr includes [first_record_program_view, erased_initial_record_program_congr]
#guard_full_output_values initial_sealing_view includes [record_seal_word_view, first_record_program_view]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.afterViewedRecordSeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.afterViewedRecordSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_record_seal_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_record_seal_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordSealWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordSealWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_seal_word_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_seal_word_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInitialSealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInitialSealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.aead_length_of_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.aead_length_of_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.aead_record_write_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.aead_record_write_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.from_record_length_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.from_record_length_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.from_record_fits_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.from_record_fits_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_post_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_post_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_record_program_fits_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_record_program_fits_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_initial_record_program_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_initial_record_program_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_record_program_joint_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_record_program_joint_congr
