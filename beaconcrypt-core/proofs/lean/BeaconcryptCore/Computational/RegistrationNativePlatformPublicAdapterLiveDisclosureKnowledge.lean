-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology
/-! Finite actual-source dependency knowledge for live disclosure. All actual replies contribute their exact values: shared raw32 bytes, whole retained root inputs and their six components, and opaque KEM/ML objects. Closure follows only the supplied finite actual source dependency DAG; arbitrary public-function guesses remain obligations of the bounded cryptographic reductions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Secret)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

inductive Value (source : RegistrationNativeMldsa.Source) (KemSK : Type) where
  | bytes (value : RatchetChain)
  | material (value : RatchetMaterial)
  | ciphertext (value : PqxdhKemIndCca.MlKem768Ciphertext)
  | input (value : pqxdh.RootKeyInput)
  | kem (value : KemSK)
  | mldsa (value : source.SigningKey)

structure Rule (source : RegistrationNativeMldsa.Source) (KemSK : Type) where
  requires : List (Value source KemSK)
  output : Value source KemSK

/-- Cross-field 32-byte aliases share one value constructor. Opaque objects and the literal full retained input are also kept. -/
def normalize (reply : Option (Secret source KemSK)) : List (Value source KemSK) :=
  let bytes := (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.recordValues reply).map Value.bytes
  match reply with
  | some (.rootInput input) => Value.input input :: bytes
  | some (.material material) => Value.material material :: bytes
  | some (.kem secret) => [Value.kem secret]
  | some (.mldsa secret) => [Value.mldsa secret]
  | _ => bytes

inductive Derivable (rules : List (Rule source KemSK)) (known : List (Value source KemSK)) : Value source KemSK → Prop where
  | given (value : Value source KemSK) (present : value ∈ known) : Derivable rules known value
  | rule (actual : Rule source KemSK) (present : actual ∈ rules)
      (inputs : ∀ value ∈ actual.requires, Derivable rules known value) : Derivable rules known actual.output

/-- Every already disclosed value remains derivable when later source observations and dependency rules are retained. -/
theorem monotone {rules laterRules : List (Rule source KemSK)} {known laterKnown : List (Value source KemSK)}
    (moreRules : rules ⊆ laterRules) (moreKnown : known ⊆ laterKnown) {value : Value source KemSK}
    (derived : Derivable rules known value) : Derivable laterRules laterKnown value := by
  induction derived with
  | given value present => exact Derivable.given value (moreKnown present)
  | rule actual present inputs ih => exact Derivable.rule actual (moreRules present) ih

/-- The exact full192-byte value is known only when the current source actually returns it. -/
theorem input_present (input : pqxdh.RootKeyInput) :
    Value.input input ∈ normalize (some (.rootInput input) : Option (Secret source KemSK)) := by
  exact List.mem_cons_self

/-- Every aligned component of that literal returned value participates in global raw-byte aliases. -/
theorem component_present (input : pqxdh.RootKeyInput) (index : Fin 6) :
    Value.bytes (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.rootInputBlock input index) ∈
      normalize (some (.rootInput input) : Option (Secret source KemSK)) := by
  apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨index, List.mem_finRange index, rfl⟩, rfl⟩

/-- Ed and DH disclosures with the same literal32 bytes are interchangeable as reconstruction inputs. -/
theorem identity_dh (seed : PqxdhJointIdentity.IdentitySeed) :
    normalize (some (.identity seed) : Option (Secret source KemSK)) = normalize (some (.dh seed)) := rfl

/-- An opaque KEM secret retains an explicit dependency atom rather than disappearing from freshness. -/
theorem kem_present (secret : KemSK) : Value.kem secret ∈ normalize (some (.kem secret) : Option (Secret source KemSK)) :=
  List.mem_singleton_self _

/-- A disclosed ML signing secret retains its exact authority value for authentication-time checks. -/
theorem mldsa_present (secret : source.SigningKey) : Value.mldsa secret ∈ normalize (some (.mldsa secret) : Option (Secret source KemSK)) :=
  List.mem_singleton_self _

/-- A missing source field grants no knowledge. -/
theorem rejected : normalize (none : Option (Secret source KemSK)) = [] := rfl

/-- One real source reply contributes at most seven finite atoms, including a full root input and its six components. -/
theorem normalize_bound (reply : Option (Secret source KemSK)) : (normalize reply).length ≤ 7 := by
  cases reply with
  | none => simp [normalize, RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.recordValues]
  | some value => cases value <;> simp [normalize, RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.recordValues]


/-- Skipped material retains its complete key and nonce, as well as its normalized32-byte key alias. -/
theorem material_present (material : RatchetMaterial) :
    Value.material material ∈ normalize (some (.material material) : Option (Secret source KemSK)) := List.mem_cons_self

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.monotone

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.input_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.input_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.component_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.component_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.identity_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.identity_dh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.kem_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.kem_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.mldsa_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.mldsa_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.rejected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.normalize_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.normalize_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.material_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.material_present
