-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipe
/-! Every resolved primitive operand has a literal membership witness in the executable known pool. Whole root inputs can alternatively be assembled from six separately known raw32 values. This is a local source-compiler invariant; no hidden-valued graph or freshness predicate is passed to resolution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeOperands
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge (Value)
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipe
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

theorem word_present (pool : List (Value source KemSK)) (index : Nat) (value : RatchetChain)
    (found : word pool index = some value) : Value.bytes value ∈ pool := by
  unfold word at found
  split at found
  next actual present =>
    cases found
    exact List.mem_of_getElem? present
  next rejected => cases found

theorem rootInput_present (pool : List (Value source KemSK)) (index : Nat) (value : pqxdh.RootKeyInput)
    (found : rootInput pool index = some value) : Value.input value ∈ pool := by
  unfold rootInput at found
  split at found
  next actual present =>
    cases found
    exact List.mem_of_getElem? present
  next rejected => cases found

theorem kemSecret_present (pool : List (Value source KemSK)) (index : Nat) (value : KemSK)
    (found : kemSecret pool index = some value) : Value.kem value ∈ pool := by
  unfold kemSecret at found
  split at found
  next actual present =>
    cases found
    exact List.mem_of_getElem? present
  next rejected => cases found

theorem kemCiphertext_present (pool : List (Value source KemSK)) (index : Nat) (value : PqxdhKemIndCca.MlKem768Ciphertext)
    (found : kemCiphertext pool index = some value) : Value.ciphertext value ∈ pool := by
  unfold kemCiphertext at found
  split at found
  next actual present =>
    cases found
    exact List.mem_of_getElem? present
  next rejected => cases found

inductive Covered (pool : List (Value source KemSK)) : Request source KemSK → Prop where
  | edPublic {seed} : Value.bytes seed ∈ pool → Covered pool (.edPublic seed)
  | convertedPublic {seed} : Value.bytes seed ∈ pool → Covered pool (.convertedPublic seed)
  | scalarPublic {scalar} : Value.bytes scalar ∈ pool → Covered pool (.scalarPublic scalar)
  | convertSeed {seed} : Value.bytes seed ∈ pool → Covered pool (.convertSeed seed)
  | convert {input} : Value.bytes input ∈ pool → Covered pool (.convertPublic input)
  | static {seed peer} : Value.bytes seed ∈ pool → Value.bytes peer ∈ pool → Covered pool (.staticDh seed peer)
  | curve {scalar peer} : Value.bytes scalar ∈ pool → Value.bytes peer ∈ pool → Covered pool (.curveDh scalar peer)
  | whole {input} : Value.input input ∈ pool → Covered pool (.root input)
  | components {a b c d e f} : Value.bytes a ∈ pool → Value.bytes b ∈ pool → Value.bytes c ∈ pool →
      Value.bytes d ∈ pool → Value.bytes e ∈ pool → Value.bytes f ∈ pool → Covered pool (.root (join a b c d e f))
  | initial {second parent} : Value.bytes parent ∈ pool → Covered pool (.initial second parent)
  | ratchet {projection parent} : Value.bytes parent ∈ pool → Covered pool (.ratchet projection parent)
  | kem {secret ciphertext} : Value.kem secret ∈ pool → Value.ciphertext ciphertext ∈ pool → Covered pool (.decapsulate secret ciphertext)

/-- Successful instruction resolution supplies every actual primitive operand from already known values, including all six cross-field root components. -/
theorem resolve_covered (pool : List (Value source KemSK)) (operation : Operation) (request : Request source KemSK)
    (resolved : resolve pool operation = some request) : Covered pool request := by
  cases operation with
  | edPublic index =>
    obtain ⟨value, found, same⟩ := Option.map_eq_some_iff.mp resolved
    subst request
    exact Covered.edPublic (word_present pool index value found)
  | convertedPublic index =>
    obtain ⟨value, found, same⟩ := Option.map_eq_some_iff.mp resolved
    subst request
    exact Covered.convertedPublic (word_present pool index value found)
  | scalarPublic index =>
    obtain ⟨value, found, same⟩ := Option.map_eq_some_iff.mp resolved
    subst request
    exact Covered.scalarPublic (word_present pool index value found)
  | convertSeed index =>
    obtain ⟨value, found, same⟩ := Option.map_eq_some_iff.mp resolved
    subst request
    exact Covered.convertSeed (word_present pool index value found)
  | convertPublic index =>
    obtain ⟨value, found, same⟩ := Option.map_eq_some_iff.mp resolved
    subst request
    exact Covered.convert (word_present pool index value found)
  | staticDh seed peer =>
    obtain ⟨first, hfirst, rest⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨second, hsecond, last⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj last
    exact Covered.static (word_present pool seed first hfirst) (word_present pool peer second hsecond)
  | curveDh scalar peer =>
    obtain ⟨first, hfirst, rest⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨second, hsecond, last⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj last
    exact Covered.curve (word_present pool scalar first hfirst) (word_present pool peer second hsecond)
  | root index =>
    obtain ⟨value, found, same⟩ := Option.map_eq_some_iff.mp resolved
    subst request
    exact Covered.whole (rootInput_present pool index value found)
  | initial second index =>
    obtain ⟨value, found, same⟩ := Option.map_eq_some_iff.mp resolved
    subst request
    exact Covered.initial (word_present pool index value found)
  | ratchet projection index =>
    obtain ⟨value, found, same⟩ := Option.map_eq_some_iff.mp resolved
    subst request
    exact Covered.ratchet (word_present pool index value found)
  | decapsulate secret ciphertext =>
    obtain ⟨first, hfirst, rest⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨second, hsecond, last⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj last
    exact Covered.kem (kemSecret_present pool secret first hfirst) (kemCiphertext_present pool ciphertext second hsecond)
  | components first second third fourth fifth sixth =>
    obtain ⟨a, ha, tail⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨b, hb, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨c, hc, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨d, hd, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨e, he, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨f, hf, tail⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj tail
    exact Covered.components (word_present pool first a ha) (word_present pool second b hb)
      (word_present pool third c hc) (word_present pool fourth d hd)
      (word_present pool fifth e he) (word_present pool sixth f hf)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeOperands

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeOperands.word_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeOperands.word_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeOperands.rootInput_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeOperands.rootInput_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeOperands.kemSecret_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeOperands.kemSecret_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeOperands.kemCiphertext_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeOperands.kemCiphertext_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeOperands.resolve_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeOperands.resolve_covered
