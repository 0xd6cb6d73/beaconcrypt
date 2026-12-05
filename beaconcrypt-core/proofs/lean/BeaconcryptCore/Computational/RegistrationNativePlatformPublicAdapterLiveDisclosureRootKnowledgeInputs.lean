-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource
/-! An actually known literal192-byte input permits HKDF of those same bytes, even if no private source root demand used that input. Only explicit input facts are inventoried; rules grant no original preimage of an erased source field. The evaluator executes the same existing known-input source instruction. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge (Value Rule Derivable)
open RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction (wholeInput rootValue)
variable {source : RegistrationNativeMldsa.Source} {I KemSK : Type} {base : OracleSpec I}

def literal : Value source KemSK → Option pqxdh.RootKeyInput
  | .input input => some input
  | _ => none

def inputs (known : List (Value source KemSK)) : List pqxdh.RootKeyInput := known.filterMap literal

noncomputable def rules (crypto : Pqxdh.Crypto) (known : List (Value source KemSK)) : List (Rule source KemSK) :=
  (inputs known).map (wholeInput crypto)

/-- Each inventoried input is the exact literal value of an existing fact. -/
theorem input_known (known : List (Value source KemSK)) (input : pqxdh.RootKeyInput)
    (present : input ∈ inputs known) : Value.input input ∈ known := by
  obtain ⟨value, inside, same⟩ := List.mem_filterMap.mp present
  cases value <;> simp_all [literal]

/-- Every actual input fact contributes its public whole-input calculation. -/
theorem present (crypto : Pqxdh.Crypto) (known : List (Value source KemSK)) (input : pqxdh.RootKeyInput)
    (inside : Value.input input ∈ known) : wholeInput crypto input ∈ rules crypto known := by
  apply List.mem_map.mpr
  exact ⟨input, List.mem_filterMap.mpr ⟨Value.input input, inside, rfl⟩, rfl⟩

/-- Every added rule uses only an exact inventoried input, rather than a privately restored original source preimage. -/
theorem rule_known (crypto : Pqxdh.Crypto) (known : List (Value source KemSK)) (actual : Rule source KemSK)
    (inside : actual ∈ rules crypto known) :
    ∃ input, Value.input input ∈ known ∧ actual = wholeInput crypto input := by
  obtain ⟨input, stored, same⟩ := List.mem_map.mp inside
  exact ⟨input, input_known known input stored, same.symm⟩

/-- A known literal input derives its actual HKDF result under its single explicit knowledge prerequisite. -/
theorem derived (crypto : Pqxdh.Crypto) (actualRules : List (Rule source KemSK)) (known : List (Value source KemSK))
    (input : pqxdh.RootKeyInput) (inside : wholeInput crypto input ∈ actualRules)
    (available : Derivable actualRules known (.input input)) :
    Derivable actualRules known (.bytes (rootValue crypto input)) := by
  exact Derivable.rule _ inside (by
    intro value member
    simp only [wholeInput, List.mem_singleton] at member
    subst value
    exact available)

/-- At most one whole-input rule is added per finite known fact, including duplicates. -/
theorem bound (crypto : Pqxdh.Crypto) (known : List (Value source KemSK)) :
    (rules crypto known).length ≤ known.length := by
  simpa only [rules, List.length_map, inputs] using List.length_filterMap_le literal known

/-- The rule output is exactly the existing key-free VM's literal whole-input source calculation. -/
theorem vm (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (input : pqxdh.RootKeyInput) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.result (source := source)
      setup functional (.root input) = some (wholeInput setup.source.crypto input).output := rfl

/-- The empty source fact list invents no root-input computation. -/
theorem empty (crypto : Pqxdh.Crypto) : rules (source := source) (KemSK := KemSK) crypto [] = [] := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs.input_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs.input_known
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs.present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs.present
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs.rule_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs.rule_known
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs.derived' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs.derived
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs.bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs.bound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs.vm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs.vm
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs.empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs.empty
