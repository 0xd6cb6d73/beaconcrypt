-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureCreatorBody
/-! Normalize the actual generic initial-opening admission. The same key-id and first-eight-byte check retains the actual generic kernel and application suffix, including every rejection branch. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement
open BeaconcryptCore.Refinement.RegistrationInputs
open BeaconcryptCore.Refinement.RegistrationPublication

/-- The actual admitted generic completion retains its original control, binding and kernel, and the actual suffix. -/
def admittedOpened {Kernel : Type} (agreement : agreement.BeaconAgreement) (kernel : Kernel)
    (plaintext : Slice U8) : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel :=
  ⟨⟨agreement.candidate.server_binding, agreement.candidate.assigned_key_id⟩,
    completedBinding agreement.binding agreement.candidate.assigned_key_id, kernel, plaintext.drop 8#usize⟩

/-- The complete actual nonempty plaintext admission checks only its source-owned key-id and all first eight bytes. -/
theorem after_open_nonempty {Kernel : Type} (agreement : agreement.BeaconAgreement)
    (rejected : pqxdh.BeaconAborted) (kernel : Kernel) (opened : record.OpenedRecord (Slice U8))
    (nonempty : 8 < opened.plaintext.val.length) :
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen
        agreement rejected kernel (.Some opened) =
      ok (if opened.key_id = agreement.candidate.server_binding.identity_key_id ∧
          (opened.plaintext.val.take 8).map absByte = Pqxdh.LE64 agreement.candidate.assigned_key_id.val
        then .Ok (admittedOpened agreement kernel opened.plaintext) else .Err rejected) := by
  obtain ⟨expected, expectedRun, expectedBytes⟩ :=
    registration_key_id_binding_abs agreement.candidate.assigned_key_id
  let boundPart : Slice U8 := ⟨opened.plaintext.val.take 8, by
    have size := opened.plaintext.property
    simp only [List.length_take]
    omega⟩
  let applicationPart := opened.plaintext.drop 8#usize
  have splitRun : core.slice.Slice.split_at opened.plaintext
      pqxdh.REGISTRATION_KEY_ID_BINDING_SIZE = ok (boundPart, applicationPart) := by
    simp [core.slice.Slice.split_at, rust_primitives.slice.slice_split_at,
      Aeneas.Std.core.slice.Slice.split_at, pqxdh.REGISTRATION_KEY_ID_BINDING_SIZE,
      Slice.length, Nat.le_of_lt nonempty, List.splitAt_eq, boundPart, applicationPart, Slice.drop]
  obtain ⟨converted, convertedRun, convertedFacts⟩ := copied_slice_exact 8#usize boundPart
  cases converted with
  | Err error =>
    exact False.elim (convertedFacts (by
      simp [boundPart, List.length_take, Nat.min_eq_left (Nat.le_of_lt nonempty)]))
  | Ok bound =>
    have boundBytes : absBytes bound = (opened.plaintext.val.take 8).map absByte := by
      simp [absBytes, convertedFacts.1, boundPart]
    have longEnough : pqxdh.REGISTRATION_KEY_ID_BINDING_SIZE.val < opened.plaintext.val.length := by
      simpa [pqxdh.REGISTRATION_KEY_ID_BINDING_SIZE] using nonempty
    by_cases sender : opened.key_id = agreement.candidate.server_binding.identity_key_id <;>
      by_cases bytes : (opened.plaintext.val.map absByte).take 8 = Pqxdh.LE64 agreement.candidate.assigned_key_id.val
    all_goals simp [RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen,
      core.slice.Slice.len, rust_primitives.slice.slice_length,
      Nat.not_le.mpr longEnough, splitRun, convertedRun, pqxdh.authenticate_registration_key_id_binding,
      pqxdh.BeaconRegistrationCandidate.key_id_binding, expectedRun, array_eq_abs,
      boundBytes, expectedBytes, sender, bytes, pqxdh.AuthenticatedBeaconRegistration.assigned_key_id,
      session.CompletedRegistrationBinding.finish, pqxdh.beacon_commit, admittedOpened, completedBinding,
      applicationPart]

/-- Every actual successful-opening input has the exact length/key-id/prefix admission, including short plaintext rejection. -/
theorem after_open_exact {Kernel : Type} (agreement : agreement.BeaconAgreement)
    (rejected : pqxdh.BeaconAborted) (kernel : Kernel) (opened : record.OpenedRecord (Slice U8)) :
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen
        agreement rejected kernel (.Some opened) =
      ok (if 8 < opened.plaintext.val.length ∧
          opened.key_id = agreement.candidate.server_binding.identity_key_id ∧
          (opened.plaintext.val.take 8).map absByte = Pqxdh.LE64 agreement.candidate.assigned_key_id.val
        then .Ok (admittedOpened agreement kernel opened.plaintext) else .Err rejected) := by
  by_cases nonempty : 8 < opened.plaintext.val.length
  · simpa only [nonempty, true_and] using after_open_nonempty agreement rejected kernel opened nonempty
  · have short : opened.plaintext.val.length ≤ 8 := Nat.le_of_not_gt nonempty
    simp [RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen,
      core.slice.Slice.len, rust_primitives.slice.slice_length,
      pqxdh.REGISTRATION_KEY_ID_BINDING_SIZE, short, nonempty]

/-- The selected opened application suffix is observed only through its length, while its entire control/binding/kernel stay unchanged. -/
def openedCompletionView {Kernel : Type}
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) :
    pqxdh.BeaconEstablished × session.SessionBinding × Kernel × Nat :=
  (completed.control, completed.binding, completed.kernel, completed.application.val.length)

/-- Preserve every original Rust outcome, projecting only the successful suffix field. -/
def openedOutcomeView {Kernel : Type}
    (value : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted)) :
    RustM (core.result.Result (pqxdh.BeaconEstablished × session.SessionBinding × Kernel × Nat) pqxdh.BeaconAborted) :=
  RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome openedCompletionView value

/-- The actual generic admission and projected reply depend on the plaintext only through length and the exact authenticated prefix. -/
theorem after_open_view_equal {Kernel : Type} (agreement : agreement.BeaconAgreement)
    (rejected : pqxdh.BeaconAborted) (kernel : Kernel)
    (left right : record.OpenedRecord (Slice U8))
    (key_same : left.key_id = right.key_id)
    (length_same : left.plaintext.val.length = right.plaintext.val.length)
    (prefix_same : (left.plaintext.val.take 8).map absByte = (right.plaintext.val.take 8).map absByte) :
    openedOutcomeView (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen
      agreement rejected kernel (.Some left)) =
    openedOutcomeView (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen
      agreement rejected kernel (.Some right)) := by
  rw [after_open_exact, after_open_exact, length_same, key_same, prefix_same]
  split
  · simp [openedOutcomeView, RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome,
      RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.successful,
      openedCompletionView, admittedOpened, Slice.drop, List.length_drop, length_same]
  · rfl

/-- A failed actual opening retains the supplied rejection without installing a completion. -/
theorem after_open_none {Kernel : Type} (agreement : agreement.BeaconAgreement)
    (rejected : pqxdh.BeaconAborted) (kernel : Kernel) :
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen
      agreement rejected kernel .None = ok (.Err rejected) := rfl

/-- Pick a bounded plaintext only from the supplied kept-view fibre; unreachable views use the original empty slice. -/
noncomputable def keptOpenedSlice {Kept : Type} (keep : Pqxdh.Bytes → Kept) (value : Kept) : Slice U8 := by
  classical
  exact if exists_input : ∃ input : Slice U8, keep (input.val.map absByte) = value
    then Classical.choose exists_input else Slice.new U8

/-- Every actual kept slice supplies its own fibre membership internally. -/
theorem kept_opened_slice_actual {Kept : Type} (keep : Pqxdh.Bytes → Kept) (input : Slice U8) :
    keep ((keptOpenedSlice keep (keep (input.val.map absByte))).val.map absByte) =
      keep (input.val.map absByte) := by
  classical
  have actual : ∃ candidate : Slice U8, keep (candidate.val.map absByte) = keep (input.val.map absByte) := ⟨input, rfl⟩
  simp only [keptOpenedSlice, dite_eq_left actual]
  exact Classical.choose_spec actual

/-- Canonical initial admission uses only the kept whole plaintext, original key-id/sequence and actual kernel. -/
noncomputable def erasedAfterOpen {Kept Kernel : Type} (keep : Pqxdh.Bytes → Kept)
    (agreement : agreement.BeaconAgreement) (rejected : pqxdh.BeaconAborted) (kernel : Kernel)
    (keyId sequence : U64) (value : Kept) :
    RustM (core.result.Result (pqxdh.BeaconEstablished × session.SessionBinding × Kernel × Nat) pqxdh.BeaconAborted) :=
  openedOutcomeView (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen
    agreement rejected kernel (.Some ⟨keptOpenedSlice keep value, keyId, sequence⟩))

/-- At the selected initial cell, Fits supplies every plaintext-dependent check internally; no equality of challenge payload views is assumed. -/
theorem after_open_kept {Kept Kernel : Type} (keep : Pqxdh.Bytes → Kept)
    (fits : Fits keep .serverToBeacon 0)
    (agreement : agreement.BeaconAgreement) (rejected : pqxdh.BeaconAborted) (kernel : Kernel)
    (input : Slice U8) (keyId sequence : U64) :
    openedOutcomeView (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen
      agreement rejected kernel (.Some ⟨input, keyId, sequence⟩)) =
    erasedAfterOpen keep agreement rejected kernel keyId sequence (keep (input.val.map absByte)) := by
  unfold erasedAfterOpen
  apply after_open_view_equal
  · rfl
  · have same := fits_length fits (kept_opened_slice_actual keep input)
    simpa only [List.length_map] using same.symm
  · have same := fits_prefix fits rfl (kept_opened_slice_actual keep input)
    simpa only [List.map_take] using same.symm

#guard_full_output_values erasedAfterOpen includes [openedOutcomeView, RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen, keptOpenedSlice]
#guard_full_output_values after_open_kept includes [fits_length, fits_prefix, kept_opened_slice_actual]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.admittedOpened' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.admittedOpened

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_open_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_open_nonempty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_open_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_open_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.openedCompletionView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.openedCompletionView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.openedOutcomeView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.openedOutcomeView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_open_view_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_open_view_equal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_open_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_open_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.keptOpenedSlice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.keptOpenedSlice

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.kept_opened_slice_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.kept_opened_slice_actual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAfterOpen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAfterOpen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_open_kept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_open_kept
