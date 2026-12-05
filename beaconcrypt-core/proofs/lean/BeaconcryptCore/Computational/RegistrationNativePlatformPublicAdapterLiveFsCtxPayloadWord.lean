-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RawCtxSelectedMessageOpening
import Mathlib.Data.Nat.Digits.Lemmas
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Explicit private fixed-width scalar framing for CTX primitive envelopes. This codec is reduction bookkeeping and does not alter protocol serialization. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadWord
open CtxRomAuth
/-- Explicit little-endian encoding of an index into exactly eight scalar bytes. -/
def wordOfIndex (index : Fin (256 ^ 8)) : FixedBytes 8 :=
  let digits := Nat.digits 256 index.val
  ⟨(digits ++ List.replicate (8 - digits.length) 0).map UInt8.ofNat, by
    have bounded : digits.length ≤ 8 := (Nat.digits_length_le_iff (by decide : 1 < 256) index.val).mpr index.isLt
    simp only [List.length_map, List.length_append, List.length_replicate]
    omega⟩

/-- The explicit scalar byte encoding recovers its finite index. -/
theorem wordOfIndex_decode (index : Fin (256 ^ 8)) :
    Nat.ofDigits 256 ((wordOfIndex index).toList.map UInt8.toNat) = index.val := by
  have bounded : ∀ digit ∈ Nat.digits 256 index.val ++ List.replicate (8 - (Nat.digits 256 index.val).length) 0,
      digit < 256 := by
    intro digit member
    simp only [List.mem_append, List.mem_replicate] at member
    rcases member with digits | ⟨_, rfl⟩
    · exact Nat.digits_lt_base (by decide) digits
    · decide
  have mapped : ((Nat.digits 256 index.val ++ List.replicate (8 - (Nat.digits 256 index.val).length) 0).map UInt8.ofNat).map UInt8.toNat =
      Nat.digits 256 index.val ++ List.replicate (8 - (Nat.digits 256 index.val).length) 0 := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id' (Nat.digits 256 index.val ++ List.replicate (8 - (Nat.digits 256 index.val).length) 0)]
    apply List.map_congr_left
    intro digit member
    exact Nat.mod_eq_of_lt (bounded digit member)
  change Nat.ofDigits 256 (((Nat.digits 256 index.val ++ List.replicate (8 - (Nat.digits 256 index.val).length) 0).map UInt8.ofNat).map UInt8.toNat) = _
  rw [mapped, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]

/-- Different bounded counters produce different exact scalar bytes. -/
theorem wordOfIndex_injective : Function.Injective wordOfIndex := by
  intro left right equal
  apply Fin.ext
  have decoded := congrArg (fun nonce => Nat.ofDigits 256 (nonce.toList.map UInt8.toNat)) equal
  simpa only [wordOfIndex_decode] using decoded


/-- Encode the exact native unsigned scalar into eight private metadata bytes. -/
def word (value : Std.U64) : FixedBytes 8 :=
  wordOfIndex ⟨value.val, by change value.val < 2 ^ 64; exact value.bv.isLt⟩

/-- The private decoder reconstructs the exact admitted source scalar. -/
theorem word_decode (value : Std.U64) :
    Nat.ofDigits 256 ((word value).toList.map UInt8.toNat) = value.val :=
  wordOfIndex_decode _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadWord.wordOfIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadWord.wordOfIndex

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadWord.wordOfIndex_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadWord.wordOfIndex_decode

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadWord.wordOfIndex_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadWord.wordOfIndex_injective

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadWord.word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadWord.word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadWord.word_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadWord.word_decode

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadWord.word_decode includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadWord.wordOfIndex_decode]
