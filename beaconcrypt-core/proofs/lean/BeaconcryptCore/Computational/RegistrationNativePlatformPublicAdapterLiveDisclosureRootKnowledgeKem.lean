-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules
import BeaconcryptCore.Computational.PqxdhChallengeSecretRouting
/-! The existing functional decapsulation boundary generates finite public algorithm edges from actual private generated-key inventory and exact known ciphertext atoms. No public-key equality selects a secret or grants a shared value as a fact. Actual encapsulation correctness and its concrete averaged family loss remain separate from this construction. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeKem
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge (Value Rule)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules (Hit)
open PqxdhKemIndCca (MlKemScheme MlKem768Ciphertext MlKemSharedSecret)
open PqxdhChallengeSecretRouting (FunctionalDecapsulation)
variable {n : Nat} {I KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

noncomputable def inventory
    (hits : List (Hit (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (current : PqxdhLiveKemBirth.Pool KemSK) : List KemSK :=
  hits.flatMap (fun hit => hit.before.1.2.keys.map Prod.snd) ++ current.keys.map Prod.snd

def ciphertexts (known : List (Value source KemSK)) : List MlKem768Ciphertext :=
  known.filterMap (fun value => match value with | .ciphertext ciphertext => some ciphertext | _ => none)

noncomputable def recipes (kem : MlKemScheme (baseSpec := base) (SK := KemSK)) (functional : FunctionalDecapsulation kem)
    (keys : List KemSK) (publicOperands : List MlKem768Ciphertext) : List (Rule source KemSK) :=
  keys.flatMap (fun secret => publicOperands.filterMap (fun ciphertext =>
    (functional.result secret ciphertext).map (fun shared =>
      RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.kem secret ciphertext shared)))

/-- A literal known ciphertext participates independently of its parser, owner, source role or public-key bytes. -/
theorem ciphertext_present (known : List (Value source KemSK)) (ciphertext : MlKem768Ciphertext)
    (present : Value.ciphertext ciphertext ∈ known) : ciphertext ∈ ciphertexts known :=
  List.mem_filterMap.mpr ⟨Value.ciphertext ciphertext, present, rfl⟩

/-- Every successful exact functional result contributes the corresponding explicit two-input rule. -/
theorem recipe_present (kem : MlKemScheme (baseSpec := base) (SK := KemSK)) (functional : FunctionalDecapsulation kem)
    (keys : List KemSK) (publicOperands : List MlKem768Ciphertext) (secret : KemSK) (stored : secret ∈ keys)
    (ciphertext : MlKem768Ciphertext) (publicCiphertext : ciphertext ∈ publicOperands) (shared : MlKemSharedSecret)
    (actual : functional.result secret ciphertext = some shared) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.kem (source := source) secret ciphertext shared ∈ recipes kem functional keys publicOperands := by
  exact List.mem_flatMap.mpr ⟨secret, stored, List.mem_filterMap.mpr ⟨ciphertext, publicCiphertext,
    by simp only [actual, Option.map_some]⟩⟩

/-- Each generated rule comes from an exact optional primitive output and the stated inventory entries; no recipient/key injectivity is assumed. -/
theorem recipe_source (kem : MlKemScheme (baseSpec := base) (SK := KemSK)) (functional : FunctionalDecapsulation kem)
    (keys : List KemSK) (publicOperands : List MlKem768Ciphertext) (rule : Rule source KemSK)
    (present : rule ∈ recipes kem functional keys publicOperands) :
    ∃ secret ∈ keys, ∃ ciphertext ∈ publicOperands, ∃ shared,
      functional.result secret ciphertext = some shared ∧
      rule = RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.kem secret ciphertext shared := by
  obtain ⟨secret, stored, reached⟩ := List.mem_flatMap.mp present
  obtain ⟨ciphertext, publicCiphertext, built⟩ := List.mem_filterMap.mp reached
  obtain ⟨shared, actual, same⟩ := Option.map_eq_some_iff.mp built
  exact ⟨secret, stored, ciphertext, publicCiphertext, shared, actual, same.symm⟩

/-- These edges use the existing literal decapsulation algorithm with its original public reply and no additional randomness or cache work. -/
theorem decapsulation (kem : MlKemScheme (baseSpec := base) (SK := KemSK)) (functional : FunctionalDecapsulation kem)
    (secret : KemSK) (ciphertext : MlKem768Ciphertext) (shared : MlKemSharedSecret)
    (actual : functional.result secret ciphertext = some shared) :
    kem.decaps secret ciphertext = pure (some shared) := by
  rw [functional.exact, actual]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeKem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeKem.ciphertext_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeKem.ciphertext_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeKem.recipe_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeKem.recipe_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeKem.recipe_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeKem.recipe_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeKem.decapsulation' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeKem.decapsulation
