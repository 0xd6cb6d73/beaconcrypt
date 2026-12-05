-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureFields
/-! Concrete writer continuations inspect only the retained ciphertext/encoding/metadata and application length. Local field-view laws will be composed with the same actual shared writer computation, without a writer frame or success premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- A write request uses no hidden application or seal-context plaintext bytes. -/
theorem write_request_congr {L : Type} (project : Slice U8 → L)
    (left right : registration.ServerRecordWrite)
    (same : recordWriteView project left = recordWriteView project right) :
    left.request = right.request := by
  have ciphertext : left.pending.ciphertext = right.pending.ciphertext :=
    congrArg (fun value => value.2.2.1) same
  have tag : left.pending.tag = right.pending.tag :=
    congrArg (fun value => value.2.2.2.1) same
  have commitment : left.pending.commitment = right.pending.commitment :=
    congrArg (fun value => value.2.2.2.2) same
  have sequence : left.pending.seal.sequence = right.pending.seal.sequence :=
    congrArg (fun value => value.2.1.2.2.2.1) same
  have sender : left.pending.seal.context.sender_kid = right.pending.seal.context.sender_kid :=
    congrArg (fun value => value.2.1.2.1.2.2.2.2.1) same
  have encoding : left.pending.seal.context.encoding = right.pending.seal.context.encoding :=
    congrArg (fun value => value.2.1.2.1.2.2.2.2.2) same
  simp [registration.ServerRecordWrite.request, record_effects.SealWrite.request,
    ratchet.concrete.SendSeal.impl.context, ratchet.concrete.SendSeal.impl.sequence,
    ciphertext, tag, commitment, sequence, sender, encoding]

/-- Finishing the actual writer state reads no application or context plaintext bytes. -/
theorem write_finish_congr {L Output : Type} (project : Slice U8 → L)
    (left right : registration.ServerRecordWrite)
    (same : recordWriteView project left = recordWriteView project right) (written : core.option.Option Output) :
    left.pending.finish written = right.pending.finish written := by
  have advanced : left.pending.seal.advanced = right.pending.seal.advanced :=
    congrArg (fun value => value.2.1.1) same
  have logical : left.pending.seal.logical = right.pending.seal.logical :=
    congrArg (fun value => value.2.1.2.2.1) same
  have sequence : left.pending.seal.sequence = right.pending.seal.sequence :=
    congrArg (fun value => value.2.1.2.2.2.1) same
  have target : left.pending.seal.context.target_kid = right.pending.seal.context.target_kid :=
    congrArg (fun value => value.2.1.2.1.2.2.2.1) same
  cases written <;>
    simp [record_effects.SealWrite.finish, ratchet.concrete.SendSeal.impl.context,
      ratchet.concrete.SendSeal.impl.sequence, ratchet.concrete.SendSeal.finish,
      advanced, logical, sequence, target]

/-- The actual response continuation depends on application only through its original length operation. -/
theorem write_resume_congr (left right : registration.ServerRecordWrite)
    (same : recordWriteView core.slice.Slice.len left = recordWriteView core.slice.Slice.len right)
    (written : core.option.Option (Slice U8)) : left.resume written = right.resume written := by
  have candidate : left.state.candidate = right.state.candidate :=
    congrArg (fun value => value.1.1) same
  have binding : left.state.binding = right.state.binding :=
    congrArg (fun value => value.1.2.1) same
  have length : core.slice.Slice.len left.state.application = core.slice.Slice.len right.state.application :=
    congrArg (fun value => value.1.2.2) same
  have finish := write_finish_congr core.slice.Slice.len left right same written
  simp only [registration.ServerRecordWrite.resume, candidate, binding, length, finish]

/-- The complete shared writer action is the same computation, with every failure and reached platform state retained. -/
theorem from_write_length_congr {m : Type → Type} [Monad m]
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (left right : registration.ServerRecordWrite)
    (same : recordWriteView core.slice.Slice.len left = recordWriteView core.slice.Slice.len right) :
    RegistrationNativePlatformServerRecord.fromWrite writer left =
      RegistrationNativePlatformServerRecord.fromWrite writer right := by
  have request := write_request_congr core.slice.Slice.len left right same
  have resume : registration.ServerRecordWrite.resume left = registration.ServerRecordWrite.resume right :=
    funext (write_resume_congr left right same)
  simp only [RegistrationNativePlatformServerRecord.fromWrite, request, resume]

/-- Fits preserves the actual Rust Slice length reply, not just its byte-list abstraction. -/
theorem fits_slice_len {K : Type} (keep : Pqxdh.Bytes → K)
    {direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction} {position : Nat}
    (fits : Fits keep direction position) (left right : Slice U8)
    (same : keep (TranscriptAuthParts.absSlice left) = keep (TranscriptAuthParts.absSlice right)) :
    core.slice.Slice.len left = core.slice.Slice.len right := by
  have lengths : left.val.length = right.val.length := by
    simpa only [TranscriptAuthParts.absSlice, List.length_map] using fits_length fits same
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, Slice.len, lengths]

/-- The approved whole-plaintext view internally supplies every length coordinate used by the writer. -/
theorem write_length_of_fits {K : Type} (keep : Pqxdh.Bytes → K)
    {direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction} {position : Nat}
    (fits : Fits keep direction position) (left right : registration.ServerRecordWrite)
    (same : recordWriteView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left =
      recordWriteView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) right) :
    recordWriteView core.slice.Slice.len left = recordWriteView core.slice.Slice.len right := by
  simp only [recordWriteView, serverRecordView, sendSealView, frameContextView, Prod.mk.injEq] at same ⊢
  rcases same with ⟨⟨candidate, binding, application⟩,
    ⟨advanced, ⟨plaintext, header, associated, target, sender, encoding⟩, logical, sequence, material⟩,
    ciphertext, tag, commitment⟩
  exact ⟨⟨candidate, binding, fits_slice_len keep fits _ _ application⟩,
    ⟨advanced, ⟨fits_slice_len keep fits _ _ plaintext, header, associated, target, sender, encoding⟩,
      logical, sequence, material⟩, ciphertext, tag, commitment⟩

/-- The approved fits view determines the complete real shared writer computation. -/
theorem from_write_fits_congr {m : Type → Type} [Monad m] {K : Type} (keep : Pqxdh.Bytes → K)
    {direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction} {position : Nat}
    (fits : Fits keep direction position)
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (left right : registration.ServerRecordWrite)
    (same : recordWriteView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left =
      recordWriteView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) right) :
    RegistrationNativePlatformServerRecord.fromWrite writer left =
      RegistrationNativePlatformServerRecord.fromWrite writer right :=
  from_write_length_congr writer left right (write_length_of_fits keep fits left right same)

/-- Specializing the same writer action retains the complete actual reached platform state. -/
theorem from_write_fits_run {P K : Type} (keep : Pqxdh.Bytes → K)
    {direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction} {position : Nat}
    (fits : Fits keep direction position)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : registration.ServerRecordWrite)
    (same : recordWriteView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left =
      recordWriteView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) right) (before : P) :
    (RegistrationNativePlatformServerRecord.fromWrite writer left).run before =
      (RegistrationNativePlatformServerRecord.fromWrite writer right).run before :=
  congrArg (fun action => action.run before) (from_write_fits_congr keep fits writer left right same)

#guard_full_output_values from_write_fits_congr includes [from_write_length_congr, write_length_of_fits]
#guard_full_output_values from_write_length_congr includes [write_request_congr, write_resume_congr]
#guard_full_output_values write_length_of_fits includes [fits_slice_len]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.write_request_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.write_request_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.write_finish_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.write_finish_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.write_resume_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.write_resume_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.from_write_length_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.from_write_length_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fits_slice_len' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fits_slice_len
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.write_length_of_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.write_length_of_fits
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.from_write_fits_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.from_write_fits_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.from_write_fits_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.from_write_fits_run
