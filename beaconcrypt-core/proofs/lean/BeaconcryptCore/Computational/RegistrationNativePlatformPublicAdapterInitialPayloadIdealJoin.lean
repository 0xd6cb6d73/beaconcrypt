-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPost
import BeaconcryptCore.Refinement.AdapterSealJoinBytesOverflow
/-! Equal-length initial payloads have the same public join quotient for every admitted Slice length. Representable lengths retain the actual allocation and all failures; checked overflow refuses before allocation. No additional capacity or successful-allocation premise is imposed on challenge admission. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealJoin
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory (payloadView)

/-- The whole actual join quotient agrees for equal-length initial applications, including checked overflow and every stateful allocation result. -/
theorem join_source {P E : Type}
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (header left right : Slice U8) (width : header.val.length = 8) (same : left.val.length = right.val.length)
    (previous : P) :
    (fun result => ((Option.map (fun bytes : Slice U8 => payloadView bytes.val)) <$> result.1, result.2)) <$>
      ((AdapterSealJoinBytes.join allocation header left).run).run previous =
    (fun result => ((Option.map (fun bytes : Slice U8 => payloadView bytes.val)) <$> result.1, result.2)) <$>
      ((AdapterSealJoinBytes.join allocation header right).run).run previous := by
  by_cases fits : header.val.length + left.val.length ≤ Usize.max
  · let capacity : Usize := ⟨BitVec.ofNat _ (header.val.length + left.val.length)⟩
    have power : 0 < 2 ^ Usize.numBits := pow_pos (by decide) _
    have bounded : header.val.length + left.val.length < 2 ^ Usize.numBits := by
      simp only [Usize.max] at fits
      omega
    have value : capacity.val = header.val.length + left.val.length := by
      exact Nat.mod_eq_of_lt (by simpa only [Usize.numBits] using bounded)
    exact RegistrationNativePlatformPublicAdapterInitialPayloadIdealPost.join_source
      allocation header left right width same capacity value.symm previous
  · have overflow : Usize.max < header.val.length + left.val.length := Nat.lt_of_not_ge fits
    rw [AdapterSealJoinBytesOverflow.shared_run allocation header left overflow previous,
      AdapterSealJoinBytesOverflow.shared_run allocation header right (same ▸ overflow) previous]

/-- The source slice projection uses the same join quotient without an additional size bound. -/
theorem join_slice_source {P E : Type}
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (header left right : Slice U8) (width : header.val.length = 8) (same : left.val.length = right.val.length)
    (previous : P) :
    (fun result => ((Option.map (fun bytes : Slice U8 => payloadView (TranscriptAuthParts.absSlice bytes))) <$> result.1, result.2)) <$>
      ((AdapterSealJoinBytes.join allocation header left).run).run previous =
    (fun result => ((Option.map (fun bytes : Slice U8 => payloadView (TranscriptAuthParts.absSlice bytes))) <$> result.1, result.2)) <$>
      ((AdapterSealJoinBytes.join allocation header right).run).run previous := by
  by_cases fits : header.val.length + left.val.length ≤ Usize.max
  · let capacity : Usize := ⟨BitVec.ofNat _ (header.val.length + left.val.length)⟩
    have power : 0 < 2 ^ Usize.numBits := pow_pos (by decide) _
    have bounded : header.val.length + left.val.length < 2 ^ Usize.numBits := by
      simp only [Usize.max] at fits
      omega
    have value : capacity.val = header.val.length + left.val.length := by
      exact Nat.mod_eq_of_lt (by simpa only [Usize.numBits] using bounded)
    rw [AdapterSealJoinBytes.shared_run allocation header left capacity value.symm,
      AdapterSealJoinBytes.shared_run allocation header right capacity (same ▸ value.symm)]
    simp only [Functor.map_map]
    apply congrArg (Functor.map · ((allocation (Slice.new U8) capacity).run previous))
    funext result
    cases result.1 with
    | fail error | div => rfl
    | ok reply => cases reply with
      | Err error => rfl
      | Ok success =>
        change ((.ok (some (payloadView ((header.val ++ left.val).map PqxdhRefinement.absByte))) : RustM _), result.2) =
          ((.ok (some (payloadView ((header.val ++ right.val).map PqxdhRefinement.absByte))) : RustM _), result.2)
        simp only [List.map_append]
        rw [RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.prefixed_equal
          (header.val.map PqxdhRefinement.absByte) (left.val.map PqxdhRefinement.absByte) (right.val.map PqxdhRefinement.absByte)
          (by simpa only [List.length_map] using width) (by simpa only [List.length_map] using same)]
  · have overflow : Usize.max < header.val.length + left.val.length := Nat.lt_of_not_ge fits
    rw [AdapterSealJoinBytesOverflow.shared_run allocation header left overflow previous,
      AdapterSealJoinBytesOverflow.shared_run allocation header right (same ▸ overflow) previous]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealJoin.join_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealJoin.join_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealJoin.join_slice_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealJoin.join_slice_source

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealJoin
