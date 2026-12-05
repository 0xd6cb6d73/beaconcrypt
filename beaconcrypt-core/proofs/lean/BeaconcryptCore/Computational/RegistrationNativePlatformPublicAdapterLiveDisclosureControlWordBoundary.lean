-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordChoice
/-! The false-marker half can avoid concrete first/last wire-byte constraints without identifying the abstract marker with byte parity. Boundary-bad32-byte words have at most twice the byte-set cardinality times2^248 elements. These finite existence laws do not assert any initialized public-window or source freshness property. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordBoundary
open PqxdhSecretInputKdf (RootOutput)
open PqxdhServerAuthWitnessDh (wordEncoding)
open PqxdhJointGapDh (zeroDh)

noncomputable def firstWords (bytes : Finset UInt8) : Finset RootOutput :=
  (bytes.product (Finset.univ : Finset (List.Vector UInt8 31))).image
    (fun pair => List.Vector.cons pair.1 pair.2)

/-- A first-byte constraint fixes only one actual byte of the source word. -/
theorem first_mem (bytes : Finset UInt8) (word : RootOutput) : word ∈ firstWords bytes ↔ word.head ∈ bytes := by
  classical
  constructor
  · intro present
    obtain ⟨⟨byte, tail⟩, member, same⟩ := Finset.mem_image.mp present
    cases same
    simpa only [List.Vector.head_cons] using (Finset.mem_product.mp member).1
  · intro present
    exact Finset.mem_image.mpr ⟨(word.head, word.tail), Finset.mem_product.mpr ⟨present, Finset.mem_univ _⟩,
      List.Vector.cons_head_tail word⟩

theorem tail_card : Fintype.card (List.Vector UInt8 31) = 2 ^ 248 := by
  rw [card_vector]
  have byte : Fintype.card UInt8 = 256 := by
    set_option maxRecDepth 100000 in rfl
  rw [byte]
  norm_num

/-- Every constrained first byte leaves at most31 arbitrary bytes. -/
theorem first_card (bytes : Finset UInt8) : (firstWords bytes).card ≤ bytes.card * 2 ^ 248 := by
  classical
  calc
    _ ≤ (bytes.product (Finset.univ : Finset (List.Vector UInt8 31))).card := Finset.card_image_le
    _ = bytes.card * 2 ^ 248 := by rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, tail_card]

noncomputable def boundary (bytes : Finset UInt8) : Finset RootOutput :=
  firstWords bytes ∪ (firstWords bytes).image List.Vector.reverse

/-- The two boundary events are exactly the concrete first and last source bytes. -/
theorem boundary_mem (bytes : Finset UInt8) (word : RootOutput) :
    word ∈ boundary bytes ↔ word.head ∈ bytes ∨ word.reverse.head ∈ bytes := by
  classical
  rw [boundary, Finset.mem_union, first_mem]
  constructor
  · rintro (first | last)
    · exact Or.inl first
    · obtain ⟨other, member, same⟩ := Finset.mem_image.mp last
      cases same
      exact Or.inr (by simpa only [List.Vector.reverse_reverse] using (first_mem bytes other).mp member)
  · rintro (first | last)
    · exact Or.inl first
    · exact Or.inr (Finset.mem_image.mpr ⟨word.reverse, (first_mem bytes word.reverse).mpr last,
        List.Vector.reverse_reverse⟩)

/-- The union of the two concrete boundary-byte constraints has this finite cardinality bound. -/
theorem boundary_card (bytes : Finset UInt8) : (boundary bytes).card ≤ 2 * bytes.card * 2 ^ 248 := by
  classical
  calc
    _ ≤ (firstWords bytes).card + ((firstWords bytes).image List.Vector.reverse).card := Finset.card_union_le _ _
    _ ≤ bytes.card * 2 ^ 248 + bytes.card * 2 ^ 248 :=
      Nat.add_le_add (first_card bytes) (Finset.card_image_le.trans (first_card bytes))
    _ = 2 * bytes.card * 2 ^ 248 := by rw [← two_mul, Nat.mul_assoc]

/-- A wire-byte set smaller than64 cannot cover the entire false-marker half through boundary constraints. -/
theorem boundary_small (bytes : Finset UInt8) (small : bytes.card < 64) :
    (boundary bytes).card < 2 ^ 255 := by
  have coefficient : 2 * bytes.card < 128 := by omega
  calc
    _ ≤ 2 * bytes.card * 2 ^ 248 := boundary_card bytes
    _ < 128 * 2 ^ 248 := Nat.mul_lt_mul_of_pos_right coefficient (by positivity)
    _ = 2 ^ 255 := by norm_num

/-- Any explicitly smaller combined boundary and finite word exclusion set leaves a false-marker source word. -/
theorem exists_avoiding (bytes : Finset UInt8) (excluded : Finset RootOutput)
    (small : 2 * bytes.card * 2 ^ 248 + excluded.card < 2 ^ 255) :
    ∃ word, wordEncoding word 0 = false ∧ word.head ∉ bytes ∧ word.reverse.head ∉ bytes ∧ word ∉ excluded := by
  classical
  have combined : (boundary bytes ∪ excluded).card < 2 ^ 255 :=
    (Finset.card_union_le _ _).trans_lt ((Nat.add_le_add_right (boundary_card bytes) _).trans_lt small)
  obtain ⟨word, marker, absent⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordChoice.exists_outside (boundary bytes ∪ excluded) combined
  have separated : word ∉ boundary bytes ∧ word ∉ excluded := by
    simpa only [Finset.mem_union, not_or] using absent
  have ends : ¬ (word.head ∈ bytes ∨ word.reverse.head ∈ bytes) := fun either => separated.1 ((boundary_mem bytes word).mpr either)
  exact ⟨word, marker, fun present => ends (Or.inl present), fun present => ends (Or.inr present), separated.2⟩

/-- Excluding the actual zero word additionally yields a nonzero source seed with both endpoint exclusions. -/
theorem exists_nonzero (bytes : Finset UInt8) (excluded : Finset RootOutput) (zeroExcluded : zeroDh ∈ excluded)
    (small : 2 * bytes.card * 2 ^ 248 + excluded.card < 2 ^ 255) :
    ∃ word, wordEncoding word 0 = false ∧ word ≠ zeroDh ∧ word.head ∉ bytes ∧ word.reverse.head ∉ bytes ∧ word ∉ excluded := by
  obtain ⟨word, marker, first, last, absent⟩ := exists_avoiding bytes excluded small
  exact ⟨word, marker, fun same => absent (same ▸ zeroExcluded), first, last, absent⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordBoundary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordBoundary.first_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordBoundary.first_mem
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordBoundary.tail_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordBoundary.tail_card
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordBoundary.first_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordBoundary.first_card
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordBoundary.boundary_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordBoundary.boundary_mem
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordBoundary.boundary_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordBoundary.boundary_card
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordBoundary.boundary_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordBoundary.boundary_small
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordBoundary.exists_avoiding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordBoundary.exists_avoiding
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordBoundary.exists_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordBoundary.exists_nonzero
