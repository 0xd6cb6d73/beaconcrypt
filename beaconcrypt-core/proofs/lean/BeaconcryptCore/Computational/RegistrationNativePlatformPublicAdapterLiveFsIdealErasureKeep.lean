-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute
/-! The kept view refines plaintext length at every selected cell and the initial registration prefix at Server cell zero. Whole selected plaintexts use that view; opened application suffixes retain their exact length. These pure laws impose no equality between the two challenge payload views. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- The approved kept-view condition, including the Build first-record prefix gate. -/
def Fits {K : Type} (keep : Pqxdh.Bytes → K) (direction : Direction) (position : Nat) : Prop :=
  ∀ left right, keep left = keep right →
    left.length = right.length ∧
      ((direction, position) = (.serverToBeacon, 0) → left.take 8 = right.take 8)

/-- The original initial payload view keeps exactly the length and public registration prefix. -/
def payloadKeep (plaintext : Pqxdh.Bytes) : Nat × Pqxdh.Bytes :=
  (plaintext.length, plaintext.take 8)

/-- Equal kept views preserve the exact whole plaintext length. -/
theorem fits_length {K : Type} {keep : Pqxdh.Bytes → K} {direction : Direction} {position : Nat}
    (fits : Fits keep direction position) {left right : Pqxdh.Bytes} (same : keep left = keep right) :
    left.length = right.length := (fits left right same).1

/-- At the initial Server cell, equal kept views preserve the actual Finish prefix check. -/
theorem fits_prefix {K : Type} {keep : Pqxdh.Bytes → K} {direction : Direction} {position : Nat}
    (fits : Fits keep direction position) (initial : (direction, position) = (.serverToBeacon, 0))
    {left right : Pqxdh.Bytes} (same : keep left = keep right) : left.take 8 = right.take 8 :=
  (fits left right same).2 initial

/-- Application suffix copies and Finish replies have the same length after opening. -/
theorem fits_suffix_length {K : Type} {keep : Pqxdh.Bytes → K} {direction : Direction} {position : Nat}
    (fits : Fits keep direction position) {left right : Pqxdh.Bytes} (same : keep left = keep right) :
    (left.drop 8).length = (right.drop 8).length := by
  simpa only [List.length_drop] using congrArg (fun size => size - 8) (fits_length fits same)

/-- The length-and-prefix view meets the approved condition at every challenge site. -/
theorem payload_fits (direction : Direction) (position : Nat) : Fits payloadKeep direction position :=
  fun _ _ same => ⟨congrArg Prod.fst same, fun _ => congrArg Prod.snd same⟩

/-- Length alone is a valid kept view away from the initial Server cell. -/
theorem length_fits (direction : Direction) (position : Nat)
    (other : (direction, position) ≠ (.serverToBeacon, 0)) : Fits List.length direction position :=
  fun _ _ same => ⟨same, fun initial => False.elim (other initial)⟩

/-- The identity view meets the same condition without restricting a challenge site. -/
theorem identity_fits (direction : Direction) (position : Nat) : Fits id direction position :=
  fun _ _ same => ⟨congrArg List.length same, fun _ => congrArg (List.take 8) same⟩

#guard_full_output_values payloadKeep includes [List.length, List.take]
#guard_full_output_values fits_suffix_length includes [fits_length]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.Fits' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.Fits
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payloadKeep' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payloadKeep
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fits_length' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fits_length
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fits_prefix' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fits_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fits_suffix_length' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fits_suffix_length
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_fits' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_fits
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.length_fits' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.length_fits
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.identity_fits' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.identity_fits
