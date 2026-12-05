-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh
/-! Finite control words are selected through the actual abstract bit equivalence. This avoids any unjustified relationship between a concrete byte tag and its first encoded bit. The lemma supplies no initialized source knowledge or freshness premise. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordChoice
open PqxdhSecretInputKdf (RootOutput)
open PqxdhServerAuthWitnessDh (wordEncoding)
open PqxdhJointGapDh (zeroDh)

noncomputable def unmarked (tail : Fin 255 → Bool) : RootOutput :=
  wordEncoding.symm (Fin.cons false tail)

/-- Each chosen word has the literal false marker under the source's abstract equivalence. -/
theorem unmarked_false (tail : Fin 255 → Bool) : wordEncoding (unmarked tail) 0 = false := by
  simp only [unmarked, Equiv.apply_symm_apply, Fin.cons_zero]

/-- The remaining 255 coordinates retain their complete cardinality. -/
theorem unmarked_injective : Function.Injective unmarked := by
  intro left right same
  have encoded := congrArg wordEncoding same
  simp only [unmarked, Equiv.apply_symm_apply] at encoded
  exact funext fun i => by simpa only [Fin.cons_succ] using congrFun encoded i.succ

noncomputable def candidates : Finset RootOutput := Finset.univ.image unmarked

/-- There are exactly 2^255 candidate words, independently of the noncomputable byte encoding. -/
theorem candidates_card : candidates.card = 2 ^ 255 := by
  classical
  rw [candidates, Finset.card_image_of_injective _ unmarked_injective, Finset.card_univ]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Any smaller finite exclusion set leaves a source word with a false marker. -/
theorem exists_outside (excluded : Finset RootOutput) (small : excluded.card < 2 ^ 255) :
    ∃ word, wordEncoding word 0 = false ∧ word ∉ excluded := by
  classical
  have notSubset : ¬ candidates ⊆ excluded := by
    intro included
    have bounded := Finset.card_le_card included
    rw [candidates_card] at bounded
    exact (Nat.not_le_of_lt small) bounded
  obtain ⟨word, present, absent⟩ := Finset.not_subset.mp notSubset
  obtain ⟨tail, _, same⟩ := Finset.mem_image.mp present
  exact ⟨word, same ▸ unmarked_false tail, absent⟩

/-- Including the actual zero word among exclusions yields a nonzero choice as well. -/
theorem exists_nonzero (excluded : Finset RootOutput) (zeroExcluded : zeroDh ∈ excluded)
    (small : excluded.card < 2 ^ 255) :
    ∃ word, wordEncoding word 0 = false ∧ word ≠ zeroDh ∧ word ∉ excluded := by
  obtain ⟨word, marker, absent⟩ := exists_outside excluded small
  exact ⟨word, marker, fun same => absent (same ▸ zeroExcluded), absent⟩

/-- Any prescribed finite number of distinct false-marker words can avoid the same finite knowledge set. -/
theorem exists_family (excluded : Finset RootOutput) (count : Nat)
    (small : excluded.card + count < 2 ^ 255) :
    ∃ words : List RootOutput, words.length = count ∧ words.Nodup ∧
      ∀ word ∈ words, wordEncoding word 0 = false ∧ word ∉ excluded := by
  classical
  induction count generalizing excluded with
  | zero => exact ⟨[], rfl, List.nodup_nil, by simp⟩
  | succ count ih =>
    obtain ⟨word, marker, absent⟩ := exists_outside excluded (by omega)
    have smaller : (insert word excluded).card + count < 2 ^ 255 := by
      rw [Finset.card_insert_of_notMem absent]
      omega
    obtain ⟨words, length, nodup, available⟩ := ih (insert word excluded) smaller
    refine ⟨word :: words, by simp only [List.length_cons, length], ?_, ?_⟩
    · rw [List.nodup_cons]
      exact ⟨fun present => (available word present).2 (Finset.mem_insert_self _ _), nodup⟩
    · intro value present
      rcases List.mem_cons.mp present with same | later
      · cases same
        exact ⟨marker, absent⟩
      · exact ⟨(available value later).1, fun known => (available value later).2 (Finset.mem_insert_of_mem known)⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordChoice

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordChoice.unmarked_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordChoice.unmarked_false

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordChoice.unmarked_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordChoice.unmarked_injective

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordChoice.candidates_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordChoice.candidates_card

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordChoice.exists_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordChoice.exists_outside

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordChoice.exists_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordChoice.exists_nonzero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordChoice.exists_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWordChoice.exists_family
