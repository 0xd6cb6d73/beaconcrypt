-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureWholeFields
/-! Whole-request field views supply the exact original RustM Usize length and complete actual writer computation with the SAME reached platform state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}
variable {I : Type} {base : OracleSpec I}

/-- The extracted length operation is its original RustM Usize result, determined by the actual abstract byte length. -/
theorem slice_length_of_abs_length (left right : Slice U8)
    (same : (TranscriptAuthParts.absSlice left).length = (TranscriptAuthParts.absSlice right).length) :
    core.slice.Slice.len left = core.slice.Slice.len right := by
  have natural : left.val.length = right.val.length := by
    simpa only [TranscriptAuthParts.absSlice, List.length_map] using same
  have values : (Aeneas.Std.Slice.len left).val = (Aeneas.Std.Slice.len right).val := by
    rw [Aeneas.Std.Slice.len_val, Aeneas.Std.Slice.len_val]
    exact natural
  have pureLength : Aeneas.Std.Slice.len left = Aeneas.Std.Slice.len right :=
    Aeneas.Std.UScalar.eq_of_val_eq values
  change RustM.ok (Aeneas.Std.Slice.len left) = RustM.ok (Aeneas.Std.Slice.len right)
  exact congrArg RustM.ok pureLength

/-- LOCAL material is carried from the actual pending input; no raw-key-byte classifier is guessed. -/
def recordWriteWholeFieldView {K : Type} (keep : Pqxdh.Bytes → K)
    (material : RawCtxSelectedMessageKey.Slot) (before : registration.ServerRecordWrite) :=
  recordWriteView (fun bytes => initialPlaintextView keep material
    (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext
      {before.pending.«seal».context with plaintext := bytes})) before

/-- The computed whole view supplies the exact old Rust length fields, retaining every other original coordinate. -/
theorem record_write_whole_length_fields {K : Type} (keep : Pqxdh.Bytes → K)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (material : RawCtxSelectedMessageKey.Slot) (left right : registration.ServerRecordWrite)
    (same : recordWriteWholeFieldView keep material left = recordWriteWholeFieldView keep material right) :
    recordWriteView core.slice.Slice.len left = recordWriteView core.slice.Slice.len right := by
  simp only [recordWriteWholeFieldView, recordWriteView, serverRecordView, sendSealView,
    frameContextView, Prod.mk.injEq] at same
  rcases same with ⟨⟨candidate, binding, application⟩,
    ⟨advanced, ⟨plaintext, samePrefix, associatedData, target, sender, encoding⟩, logical, sequence, opaqueMaterial⟩,
    ciphertext, tag, commitment⟩
  have applicationLength := whole_context_plaintext_length keep fits material
    {left.pending.«seal».context with plaintext := left.state.application}
    {right.pending.«seal».context with plaintext := right.state.application} samePrefix application
  have plaintextLength := whole_context_plaintext_length keep fits material
    left.pending.«seal».context right.pending.«seal».context samePrefix plaintext
  have applicationRust := slice_length_of_abs_length left.state.application right.state.application applicationLength
  have plaintextRust := slice_length_of_abs_length left.pending.«seal».context.plaintext
    right.pending.«seal».context.plaintext plaintextLength
  simp only [recordWriteView, serverRecordView, sendSealView, frameContextView, Prod.mk.injEq]
  exact ⟨⟨candidate, binding, applicationRust⟩,
    ⟨advanced, ⟨plaintextRust, samePrefix, associatedData, target, sender, encoding⟩, logical, sequence, opaqueMaterial⟩,
    ciphertext, tag, commitment⟩

/-- The SAME actual writer program, including every Rust result, follows from its computed whole input view. -/
theorem record_write_whole_program_congr {m : Type → Type} [Monad m] {K : Type}
    (keep : Pqxdh.Bytes → K) {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (material : RawCtxSelectedMessageKey.Slot)
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (left right : registration.ServerRecordWrite)
    (same : recordWriteWholeFieldView keep material left = recordWriteWholeFieldView keep material right) :
    RegistrationNativePlatformServerRecord.fromWrite writer left =
      RegistrationNativePlatformServerRecord.fromWrite writer right := by
  exact from_write_length_congr writer left right (record_write_whole_length_fields keep fits material left right same)

/-- LOCAL whole-field congruence retains the SAME complete platform computation; final endpoints supply actual material internally. -/
theorem erased_first_writer_whole_congr {K : Type} (keep : Pqxdh.Bytes → K)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (material : RawCtxSelectedMessageKey.Slot)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : registration.ServerRecordWrite)
    (same : recordWriteWholeFieldView keep material left = recordWriteWholeFieldView keep material right) :
    erasedFirstWriter (n := n) (source := source) (KemSK := KemSK) writer left =
      erasedFirstWriter (source := source) writer right := by
  have program := record_write_whole_program_congr keep fits material (Initial.platformWriter writer) left right same
  funext before
  dsimp only [erasedFirstWriter]
  rw [program]

/-- Actual word writer results and full reached platform/Word view stay joint on every original Rust branch. -/
theorem first_writer_whole_joint_congr {K : Type} (keep : Pqxdh.Bytes → K)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (material : RawCtxSelectedMessageKey.Slot)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : registration.ServerRecordWrite)
    (same : recordWriteWholeFieldView keep material left = recordWriteWholeFieldView keep material right)
    (before after : State n source P KemSK)
    (entering : slotView direction position before = slotView direction position after) :
    Prod.map id (slotView direction position) <$>
      (RegistrationNativePlatformServerRecord.fromWrite (Initial.wordWriter writer) left).run before =
    Prod.map id (slotView direction position) <$>
      (RegistrationNativePlatformServerRecord.fromWrite (Initial.wordWriter writer) right).run after := by
  rw [first_writer_view, first_writer_view, entering]
  rw [erased_first_writer_whole_congr (n := n) (source := source) (KemSK := KemSK) keep fits material writer left right same]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slice_length_of_abs_length' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slice_length_of_abs_length
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordWriteWholeFieldView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordWriteWholeFieldView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_write_whole_length_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_write_whole_length_fields
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_write_whole_program_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_write_whole_program_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_first_writer_whole_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_first_writer_whole_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_writer_whole_joint_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_writer_whole_joint_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slice_length_of_abs_length includes [
  Aeneas.Std.UScalar.eq_of_val_eq,
  Aeneas.Std.Slice.len_val]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordWriteWholeFieldView includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordWriteView,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialPlaintextView]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_write_whole_length_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.whole_context_plaintext_length,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slice_length_of_abs_length]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_write_whole_program_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.from_write_length_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_write_whole_length_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_first_writer_whole_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_write_whole_program_congr]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_writer_whole_joint_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_writer_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_first_writer_whole_congr]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
