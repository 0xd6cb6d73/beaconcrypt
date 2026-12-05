-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureVSpec
/-! Actual Pending whole-input field views derive original application/plaintext lengths from Fits and the retained actual prefix, without a kept-suffix certificate. -/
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

/-- The actual frame prefix is retained, so Fits of the whole request determines the original slice length. -/
theorem whole_context_plaintext_length {K : Type} (keep : Pqxdh.Bytes → K)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (material : RawCtxSelectedMessageKey.Slot) (left right : record_effects.SealFrameContext)
    (samePrefix : left.prefix = right.prefix)
    (same : initialPlaintextView keep material
        (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext left) =
      initialPlaintextView keep material
        (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext right)) :
    (TranscriptAuthParts.absSlice left.plaintext).length = (TranscriptAuthParts.absSlice right.plaintext).length := by
  cases leftStep : left.prefix with
  | none =>
      have rightStep : right.prefix = none := samePrefix.symm.trans leftStep
      have kept : materialPlaintextView keep material (TranscriptAuthParts.absSlice left.plaintext) =
          materialPlaintextView keep material (TranscriptAuthParts.absSlice right.plaintext) := by
        simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext,
          leftStep, rightStep, initialPlaintextView] using congrArg Prod.snd same
      exact fits_length (material_plaintext_fits keep fits material) kept
  | some header =>
      have rightStep : right.prefix = some header := samePrefix.symm.trans leftStep
      have kept : materialPlaintextView keep material
          (TranscriptAuthParts.absSlice (Std.Array.to_slice header) ++ TranscriptAuthParts.absSlice left.plaintext) =
          materialPlaintextView keep material
          (TranscriptAuthParts.absSlice (Std.Array.to_slice header) ++ TranscriptAuthParts.absSlice right.plaintext) := by
        simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext,
          leftStep, rightStep, initialPlaintextView] using congrArg Prod.snd same
      have lengths := fits_length (material_plaintext_fits keep fits material) kept
      simp only [List.length_append] at lengths
      exact Nat.add_left_cancel lengths

/-- Each source application/plaintext field is viewed through its actual whole request and material; all other fields are literal. -/
def pendingWholeFieldView {K Kernel : Type} (keep : Pqxdh.Bytes → K)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel) :=
  initialPendingView (fun bytes => initialPlaintextView keep before.material
    (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext
      {before.context with plaintext := bytes})) before

/-- Whole kept fields supply every old length coordinate internally; no equality of keep applied to a suffix is assumed. -/
theorem pending_whole_length_fields {K Kernel : Type} (keep : Pqxdh.Bytes → K)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (same : pendingWholeFieldView keep left = pendingWholeFieldView keep right) :
    initialPendingView (fun bytes => (TranscriptAuthParts.absSlice bytes).length) left =
      initialPendingView (fun bytes => (TranscriptAuthParts.absSlice bytes).length) right := by
  simp only [pendingWholeFieldView, initialPendingView, serverRecordView, frameContextView, Prod.mk.injEq] at same
  rcases same with ⟨⟨candidate, binding, application⟩, kernel,
    ⟨plaintext, samePrefix, associatedData, target, sender, encoding⟩, logical, sequence, material⟩
  rw [material] at application plaintext
  have applicationLength := whole_context_plaintext_length keep fits right.material
    {left.context with plaintext := left.state.application}
    {right.context with plaintext := right.state.application} samePrefix application
  have plaintextLength := whole_context_plaintext_length keep fits right.material left.context right.context samePrefix plaintext
  simp only [initialPendingView, serverRecordView, frameContextView, Prod.mk.injEq]
  exact ⟨⟨candidate, binding, applicationLength⟩, kernel,
    ⟨plaintextLength, samePrefix, associatedData, target, sender, encoding⟩, logical, sequence, material⟩

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.whole_context_plaintext_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.whole_context_plaintext_length
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pendingWholeFieldView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pendingWholeFieldView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pending_whole_length_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pending_whole_length_fields

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.whole_context_plaintext_length includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fits_length,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.material_plaintext_fits]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pendingWholeFieldView includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialPendingView,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialPlaintextView]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pending_whole_length_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.whole_context_plaintext_length]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
