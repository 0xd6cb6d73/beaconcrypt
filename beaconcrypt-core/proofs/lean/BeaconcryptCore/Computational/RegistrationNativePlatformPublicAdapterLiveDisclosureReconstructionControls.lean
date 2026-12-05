-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionLineage
/-! Finite dependency checks distinguish meaningful permitted later disclosures from actual key or ancestor reconstruction. These dataflow controls preserve the same complete target lineage; they do not assume primitive outputs globally distinct or claim a completed initialized cryptographic FS run. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionControls
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge (Value Rule Derivable)
open RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness
open RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology (Receipt)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

/-- A finite dependency-closed set contains every value derived from its actual initial knowledge. -/
theorem closed_values (rules : List (Rule source KemSK)) (known allowed : List (Value source KemSK))
    (initial : known ⊆ allowed)
    (closed : ∀ rule ∈ rules, (∀ value ∈ rule.requires, value ∈ allowed) → rule.output ∈ allowed)
    (value : Value source KemSK) (derived : Derivable rules known value) : value ∈ allowed := by
  induction derived with
  | given value present => exact initial present
  | rule actual present inputs ih => exact closed actual present ih

/-- If every actual source rule still lacks a required input, closure adds no secret to the real disclosed values. -/
theorem unavailable_rule (rules : List (Rule source KemSK)) (known : List (Value source KemSK))
    (missing : ∀ rule ∈ rules, ∃ value ∈ rule.requires, value ∉ known)
    (value : Value source KemSK) (derived : Derivable rules known value) : value ∈ known := by
  apply closed_values rules known known (fun _ present => present) _ value derived
  intro rule actual available
  obtain ⟨required, input, absent⟩ := missing rule actual
  exact (absent (available required input)).elim

/-- A later current chain or credential can remain eligible when its actual finite dependency checks cannot reach protected material. Authority is checked against prior knowledge before authentication. -/
theorem late_read_permitted (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (rules : List (Rule source KemSK)) (priorKnowledge : List (Value source KemSK))
    (target : Target source) (receipt : Receipt source KemSK) (later : target.authenticated ≤ receipt.sourceOrdinal)
    (missing : ∀ rule ∈ rules, ∃ value ∈ rule.requires, value ∉ known priorKnowledge [receipt])
    (material : ∀ value ∈ blocked crypto target, Value.bytes value ∉ known priorKnowledge [receipt])
    (ed : ∀ seed ∈ target.edAuthorities, Value.bytes ⟨PqxdhRootTableInitialization.rootArray seed⟩ ∉ priorKnowledge)
    (ml : ∀ secret ∈ target.mlAuthorities, Value.mldsa secret ∉ priorKnowledge) :
    Fresh crypto rules priorKnowledge target [receipt] := by
  have original : priorKnowledge ⊆ known priorKnowledge [receipt] := fun _ present => List.mem_append_left _ present
  have missingBefore : ∀ rule ∈ rules, ∃ value ∈ rule.requires, value ∉ priorKnowledge := by
    intro rule actual
    obtain ⟨value, required, absent⟩ := missing rule actual
    exact ⟨value, required, fun present => absent (original present)⟩
  have before : beforeAuthentication target [receipt] = [] := by
    simp [beforeAuthentication, Nat.not_lt.mpr later]
  constructor
  · intro value forbidden derived
    exact material value forbidden (unavailable_rule rules _ missing _ derived)
  · constructor
    · intro seed authority derived
      rw [before] at derived
      have normalized : known priorKnowledge [] = priorKnowledge := by simp [known]
      rw [normalized] at derived
      exact ed seed authority (unavailable_rule rules priorKnowledge missingBefore _ derived)
    · intro secret authority derived
      rw [before] at derived
      have normalized : known priorKnowledge [] = priorKnowledge := by simp [known]
      rw [normalized] at derived
      exact ml secret authority (unavailable_rule rules priorKnowledge missingBefore _ derived)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionControls

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionControls.closed_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionControls.closed_values

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionControls.unavailable_rule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionControls.unavailable_rule

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionControls.late_read_permitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionControls.late_read_permitted
