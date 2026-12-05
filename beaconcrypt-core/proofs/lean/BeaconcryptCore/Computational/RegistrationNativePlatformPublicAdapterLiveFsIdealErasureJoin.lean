-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureInitialSeal
/-! The actual fallible byte join reserves from the same empty vector at a capacity determined by the whole joined length. Its kept whole result and actual reached platform state are joint on every original Rust branch, including preallocation overflow. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- The approved whole-plaintext coordinate is computed from the actual ordered join operands. -/
def joinedWhole {K : Type} (keep : Pqxdh.Bytes → K) (first second : Slice U8) : K :=
  keep (TranscriptAuthParts.absSlice first ++ TranscriptAuthParts.absSlice second)

/-- Preserve all original Rust and optional branches while mapping only a successful whole byte vector. -/
def joinedResultView {K : Type} (keep : Pqxdh.Bytes → K) :
    RustM (Option (alloc.vec.Vec U8)) → RustM (Option K)
  | .fail error => .fail error
  | .div => .div
  | .ok none => .ok none
  | .ok (some bytes) => .ok (some (keep (TranscriptAuthParts.absSlice bytes)))

/-- Fits determines the exact total Slice length used by checked addition and reservation. -/
theorem joined_length_of_fits {K : Type} (keep : Pqxdh.Bytes → K)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (leftFirst leftSecond rightFirst rightSecond : Slice U8)
    (same : joinedWhole keep leftFirst leftSecond = joinedWhole keep rightFirst rightSecond) :
    leftFirst.val.length + leftSecond.val.length = rightFirst.val.length + rightSecond.val.length := by
  have lengths := fits_length fits same
  simpa only [TranscriptAuthParts.absSlice, List.length_append, List.length_map] using lengths

/-- The SAME actual allocator and reached P are retained jointly with the whole joined plaintext view. -/
theorem join_kept_run_congr {m : Type → Type} [Monad m] [LawfulMonad m] {P E K : Type}
    (keep : Pqxdh.Bytes → K) {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P m (RustM (core.result.Result Unit E)))
    (leftFirst leftSecond rightFirst rightSecond : Slice U8)
    (same : joinedWhole keep leftFirst leftSecond = joinedWhole keep rightFirst rightSecond) (before : P) :
    Prod.map (joinedResultView keep) id <$> ((AdapterSealJoinBytes.join allocation leftFirst leftSecond).run).run before =
      Prod.map (joinedResultView keep) id <$> ((AdapterSealJoinBytes.join allocation rightFirst rightSecond).run).run before := by
  have lengths := joined_length_of_fits keep fits leftFirst leftSecond rightFirst rightSecond same
  obtain ⟨addition, _run, size⟩ := Transport.checked_add_exact leftFirst.len leftSecond.len
  cases addition with
  | none =>
    have overflow : Usize.max < leftFirst.val.length + leftSecond.val.length := by
      simp only [Transport.absLength, Slice.len_val, Slice.length, UScalar.max_USize_eq] at size
      by_cases admitted : leftFirst.val.length + leftSecond.val.length ≤ Usize.max
      · rw [ite_eq_left admitted] at size
        contradiction
      · exact Nat.lt_of_not_ge admitted
    have otherOverflow : Usize.max < rightFirst.val.length + rightSecond.val.length := by
      rwa [← lengths]
    rw [AdapterSealJoinBytesOverflow.shared_run allocation leftFirst leftSecond overflow before,
      AdapterSealJoinBytesOverflow.shared_run allocation rightFirst rightSecond otherOverflow before]
  | some capacity =>
    have length : leftFirst.val.length + leftSecond.val.length = capacity.val := by
      simp only [Transport.absLength, Slice.len_val, Slice.length] at size
      split at size
      · exact (Option.some.inj size).symm
      · contradiction
    have otherLength : rightFirst.val.length + rightSecond.val.length = capacity.val := lengths.symm.trans length
    rw [AdapterSealJoinBytes.shared_run allocation leftFirst leftSecond capacity length before,
      AdapterSealJoinBytes.shared_run allocation rightFirst rightSecond capacity otherLength before]
    simp only [Functor.map_map]
    apply congrArg (fun post => post <$> (allocation (Slice.new U8) capacity).run before)
    funext result
    rcases result with ⟨outcome, reached⟩
    cases outcome with
    | fail error => rfl
    | div => rfl
    | ok reply =>
      cases reply with
      | Err error => rfl
      | Ok success =>
        apply Prod.ext
        · apply congrArg (fun kept => RustM.ok (some kept))
          simpa only [joinedWhole, TranscriptAuthParts.absSlice, List.map_append] using same
        · rfl

/-- Projecting the SAME joint equality retains the entire reached platform, not an independent paired marginal. -/
theorem join_platform_congr {m : Type → Type} [Monad m] [LawfulMonad m] {P E K : Type}
    (keep : Pqxdh.Bytes → K) {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P m (RustM (core.result.Result Unit E)))
    (leftFirst leftSecond rightFirst rightSecond : Slice U8)
    (same : joinedWhole keep leftFirst leftSecond = joinedWhole keep rightFirst rightSecond) (before : P) :
    Prod.snd <$> ((AdapterSealJoinBytes.join allocation leftFirst leftSecond).run).run before =
      Prod.snd <$> ((AdapterSealJoinBytes.join allocation rightFirst rightSecond).run).run before := by
  have joint := join_kept_run_congr keep fits allocation leftFirst leftSecond rightFirst rightSecond same before
  have mapped := congrArg (Functor.map Prod.snd) joint
  have forget : (fun actual : RustM (Option (alloc.vec.Vec U8)) × P =>
      (Prod.map (joinedResultView keep) id actual).2) = Prod.snd := by
    funext result
    rfl
  simpa only [Functor.map_map, forget] using mapped

#guard_full_output_values join_kept_run_congr includes [joined_length_of_fits, AdapterSealJoinBytes.shared_run, AdapterSealJoinBytesOverflow.shared_run]
#guard_full_output_values join_platform_congr includes [join_kept_run_congr]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.joinedWhole' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.joinedWhole

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.joinedResultView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.joinedResultView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.joined_length_of_fits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.joined_length_of_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.join_kept_run_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.join_kept_run_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.join_platform_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.join_platform_congr
