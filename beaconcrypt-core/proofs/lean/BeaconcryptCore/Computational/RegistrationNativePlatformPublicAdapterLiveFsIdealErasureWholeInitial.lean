-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureWholeWriter
/-! The actual initial-record continuation derives its original length fields from the whole-request view and preserves every Rust result and full reached platform state. -/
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

/-- The actual whole Pending view determines the original Rust length coordinates internally. -/
theorem pending_whole_rust_length_fields {K Kernel : Type} (keep : Pqxdh.Bytes → K)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (same : pendingWholeFieldView keep left = pendingWholeFieldView keep right) :
    initialPendingView core.slice.Slice.len left = initialPendingView core.slice.Slice.len right := by
  have fields := pending_whole_length_fields keep fits left right same
  simp only [initialPendingView, serverRecordView, frameContextView, Prod.mk.injEq] at fields ⊢
  rcases fields with ⟨⟨candidate, binding, application⟩, kernel,
    ⟨plaintext, samePrefix, associatedData, target, sender, encoding⟩, logical, sequence, material⟩
  have applicationRust := slice_length_of_abs_length left.state.application right.state.application application
  have plaintextRust := slice_length_of_abs_length left.context.plaintext right.context.plaintext plaintext
  exact ⟨⟨candidate, binding, applicationRust⟩, kernel,
    ⟨plaintextRust, samePrefix, associatedData, target, sender, encoding⟩, logical, sequence, material⟩

/-- The original opaque-kernel record continuation is the SAME program on equal computed whole inputs. -/
theorem initial_record_whole_program_congr {m : Type → Type} [Monad m] [LawfulMonad m] {K Kernel : Type}
    (keep : Pqxdh.Bytes → K) {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (same : pendingWholeFieldView keep left = pendingWholeFieldView keep right) (record : CtxRomRecord) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program writer left record =
      RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program writer right record := by
  have fields := pending_whole_rust_length_fields keep fits left right same
  have kernels : left.kernel = right.kernel := congrArg (fun value => value.2.1) fields
  unfold RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program
  rw [kernels]
  congr 1
  apply from_record_length_congr
  exact initial_post_view core.slice.Slice.len left right fields _

/-- The complete actual platform computation, including every Rust branch, follows without an application-keep premise. -/
theorem erased_initial_record_whole_congr {K Kernel : Type} (keep : Pqxdh.Bytes → K)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (same : pendingWholeFieldView keep left = pendingWholeFieldView keep right) (record : CtxRomRecord) :
    erasedFirstRecordProgram (n := n) (source := source) (KemSK := KemSK) writer left record =
      erasedFirstRecordProgram (source := source) writer right record := by
  have program := initial_record_whole_program_congr keep fits (Initial.platformWriter writer) left right same record
  funext before
  dsimp only [erasedFirstRecordProgram]
  rw [program]

/-- Actual continuation replies and the complete reached Word/P view stay jointly equal on every outcome. -/
theorem initial_record_whole_joint_congr {K Kernel : Type} (keep : Pqxdh.Bytes → K)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (same : pendingWholeFieldView keep left = pendingWholeFieldView keep right)
    (record : CtxRomRecord) (before after : State n source P KemSK)
    (entering : slotView direction position before = slotView direction position after) :
    Prod.map id (slotView direction position) <$>
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program (Initial.wordWriter writer) left record).run before =
    Prod.map id (slotView direction position) <$>
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program (Initial.wordWriter writer) right record).run after := by
  rw [first_record_program_view, first_record_program_view, entering]
  rw [erased_initial_record_whole_congr (n := n) (source := source) (KemSK := KemSK)
    keep direction position fits writer left right same record]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pending_whole_rust_length_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pending_whole_rust_length_fields
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_record_whole_program_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_record_whole_program_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_initial_record_whole_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_initial_record_whole_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_record_whole_joint_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_record_whole_joint_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pending_whole_rust_length_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pending_whole_length_fields,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slice_length_of_abs_length]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_record_whole_program_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.from_record_length_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_post_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pending_whole_rust_length_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_initial_record_whole_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_record_whole_program_congr]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_record_whole_joint_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_record_program_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_initial_record_whole_congr]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
