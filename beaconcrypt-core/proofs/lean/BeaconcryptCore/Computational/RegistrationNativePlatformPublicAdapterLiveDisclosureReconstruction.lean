-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge
import BeaconcryptCore.Computational.RegistrationAgreementShared
import BeaconcryptCore.Refinement.KeyAgreement
/-! Concrete reconstruction rules retain actual source HKDF/DH values and finite source lineage edges. A disclosed cleared root input computes the HKDF of that literal retained value; it never resurrects the earlier erased preimage. Opaque KEM dependencies are represented explicitly when the same actual source root recipe is assembled. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge (Value Rule Derivable normalize)
open RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness (rootInputBlock)
open RawCtxSourceChainHandles (Chain chainOf)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

noncomputable def rootValue (crypto : Pqxdh.Crypto) (input : pqxdh.RootKeyInput) : RatchetChain :=
  ⟨RegistrationAgreementShared.rootResponse crypto ⟨input.bytes, pqxdh.PQXDH_INFO⟩⟩

noncomputable def wholeInput (crypto : Pqxdh.Crypto) (input : pqxdh.RootKeyInput) : Rule source KemSK :=
  ⟨[Value.input input], Value.bytes (rootValue crypto input)⟩

noncomputable def components (crypto : Pqxdh.Crypto) (input : pqxdh.RootKeyInput) : Rule source KemSK :=
  ⟨(List.finRange 6).map (fun index => Value.bytes (rootInputBlock input index)), Value.bytes (rootValue crypto input)⟩

private theorem chunks {Byte : Type} (bytes : List Byte) (count : Nat) :
    (List.range count).flatMap (fun index => (bytes.drop (32 * index)).take 32) = bytes.take (32 * count) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    simp only [List.flatMap_singleton]
    rw [show 32 * (count + 1) = 32 * count + 32 by omega, List.take_add]

/-- The six exact normalized components reconstruct the complete returned192-byte input. -/
theorem components_bytes (input : pqxdh.RootKeyInput) :
    (List.finRange 6).flatMap (fun index => (rootInputBlock input index).bytes.val) = input.bytes.val := by
  change (List.range 6).flatMap (fun index => (input.bytes.val.drop (32 * index)).take 32) = input.bytes.val
  rw [chunks]
  exact List.take_of_length_le (by simp only [Array.length_eq, UScalar.ofNatCore_val_eq]; omega)

/-- The whole-input dependency computes exactly the existing actual source root response. -/
theorem whole_source (crypto : Pqxdh.Crypto) (input : pqxdh.RootKeyInput) :
    (wholeInput (source := source) (KemSK := KemSK) crypto input).output =
      Value.bytes ⟨RegistrationAgreementShared.rootResponse crypto ⟨input.bytes, pqxdh.PQXDH_INFO⟩⟩ := rfl

/-- Whole-input disclosure derives the actual root from the returned retained bytes. -/
theorem whole_derived (crypto : Pqxdh.Crypto) (input : pqxdh.RootKeyInput)
    (rules : List (Rule source KemSK)) (known : List (Value source KemSK))
    (actual : wholeInput crypto input ∈ rules) (present : Value.input input ∈ known) :
    Derivable rules known (Value.bytes (rootValue crypto input)) := by
  apply Derivable.rule (wholeInput crypto input) actual
  intro value found
  have same : value = Value.input input := List.mem_singleton.mp found
  subst value
  exact Derivable.given _ present

/-- Components disclosed under different fields, owners or times jointly reconstruct the same actual source root. -/
theorem components_derived (crypto : Pqxdh.Crypto) (input : pqxdh.RootKeyInput)
    (rules : List (Rule source KemSK)) (known : List (Value source KemSK))
    (actual : components crypto input ∈ rules)
    (present : ∀ index : Fin 6, Derivable rules known (Value.bytes (rootInputBlock input index))) :
    Derivable rules known (Value.bytes (rootValue crypto input)) := by
  apply Derivable.rule (components crypto input) actual
  intro value found
  obtain ⟨index, _index, rfl⟩ := List.mem_map.mp found
  exact present index

noncomputable def chain (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (next : Bool) (parent : Chain RatchetChain) : Rule source KemSK :=
  ⟨[Value.bytes (chainOf crypto id parent)],
    Value.bytes (chainOf crypto id (if next then .next parent else .first parent))⟩

/-- A finite actual source first/next edge propagates knowledge using the exact same fixed source expansion. -/
theorem chain_derived (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (next : Bool) (parent : Chain RatchetChain) (rules : List (Rule source KemSK)) (known : List (Value source KemSK))
    (actual : chain crypto next parent ∈ rules)
    (present : Derivable rules known (Value.bytes (chainOf crypto id parent))) :
    Derivable rules known (Value.bytes (chainOf crypto id (if next then .next parent else .first parent))) := by
  apply Derivable.rule (chain crypto next parent) actual
  intro value found
  have same : value = Value.bytes (chainOf crypto id parent) := List.mem_singleton.mp found
  subst value
  exact present

/-- Initial-domain knowledge propagation evaluates the actual initial45 expansion, independently of message48 edges. -/
noncomputable def initial (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (second : Bool) (parent : Chain RatchetChain) : Rule source KemSK :=
  ⟨[Value.bytes (chainOf crypto id parent)],
    Value.bytes (chainOf crypto id (if second then .initialSecond parent else .initialFirst parent))⟩

/-- Knowledge of a parent computes either actual initializer half through its own exact domain. -/
theorem initial_derived (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (second : Bool) (parent : Chain RatchetChain) (rules : List (Rule source KemSK)) (known : List (Value source KemSK))
    (actual : initial crypto second parent ∈ rules)
    (present : Derivable rules known (Value.bytes (chainOf crypto id parent))) :
    Derivable rules known (Value.bytes (chainOf crypto id (if second then .initialSecond parent else .initialFirst parent))) := by
  apply Derivable.rule (initial crypto second parent) actual
  intro value found
  have same : value = Value.bytes (chainOf crypto id parent) := List.mem_singleton.mp found
  subst value
  exact present

/-- An actual opaque KEM key dependency is explicit; a matching secret disclosed under another owner has the same authority. -/
def kem (secret : KemSK) (ciphertext : PqxdhKemIndCca.MlKem768Ciphertext) (shared : PqxdhKemIndCca.MlKemSharedSecret) : Rule source KemSK :=
  ⟨[Value.kem secret, Value.ciphertext ciphertext], Value.bytes ⟨PqxdhRootTableInitialization.rootArray shared⟩⟩

/-- A matching disclosed KEM secret together with the actual public ciphertext activates that same source dependency, independent of its read request label. -/
theorem kem_derived (secret : KemSK) (ciphertext : PqxdhKemIndCca.MlKem768Ciphertext) (shared : PqxdhKemIndCca.MlKemSharedSecret)
    (rules : List (Rule source KemSK)) (known : List (Value source KemSK))
    (actual : kem secret ciphertext shared ∈ rules) (present : Value.kem secret ∈ known)
    (publicCiphertext : Value.ciphertext ciphertext ∈ known) :
    Derivable rules known (Value.bytes ⟨PqxdhRootTableInitialization.rootArray shared⟩) := by
  apply Derivable.rule (kem secret ciphertext shared) actual
  intro value found
  rcases List.mem_cons.mp found with same | last
  · subst value
    exact Derivable.given _ present
  · have same : value = Value.ciphertext ciphertext := List.mem_singleton.mp last
    subst value
    exact Derivable.given _ publicCiphertext


/-- Static converted-DH authority follows the exact disclosed seed bytes and the actual optional primitive reply. -/
def staticDh (joint : PqxdhJointIdentity.Primitives) (seed : PqxdhJointIdentity.IdentitySeed)
    (peer : PqxdhJointIdentity.PeerEncoding) : Option (Rule source KemSK) :=
  (joint.staticDh seed peer).map (fun shared =>
    ⟨[Value.bytes ⟨PqxdhRootTableInitialization.rootArray seed⟩, Value.bytes ⟨PqxdhRootTableInitialization.rootArray peer⟩],
      Value.bytes ⟨PqxdhRootTableInitialization.rootArray shared⟩⟩)

/-- Ordinary scalar-DH uses the same normalized raw32 namespace, including Ed/DH and cross-field aliases. -/
def curveDh (joint : PqxdhJointIdentity.Primitives) (dh : PqxdhJointGapDh.DhInterface joint)
    (scalar : PqxdhJointGapDh.ScalarBytes) (peer : PqxdhJointIdentity.PeerEncoding) : Option (Rule source KemSK) :=
  (dh.dh scalar peer).map (fun shared =>
    ⟨[Value.bytes ⟨PqxdhRootTableInitialization.rootArray scalar⟩, Value.bytes ⟨PqxdhRootTableInitialization.rootArray peer⟩],
      Value.bytes ⟨PqxdhRootTableInitialization.rootArray shared⟩⟩)

/-- Successful static-DH recipe construction is tied to the exact optional source primitive output. -/
theorem static_source (joint : PqxdhJointIdentity.Primitives) (seed : PqxdhJointIdentity.IdentitySeed)
    (peer : PqxdhJointIdentity.PeerEncoding) (actual : Rule source KemSK)
    (built : staticDh joint seed peer = some actual) :
    ∃ shared, joint.staticDh seed peer = some shared ∧ actual =
      ⟨[Value.bytes ⟨PqxdhRootTableInitialization.rootArray seed⟩, Value.bytes ⟨PqxdhRootTableInitialization.rootArray peer⟩],
        Value.bytes ⟨PqxdhRootTableInitialization.rootArray shared⟩⟩ := by
  cases result : joint.staticDh seed peer with
  | none => simp only [staticDh, result, Option.map_none] at built; cases built
  | some shared =>
    simp only [staticDh, result, Option.map_some, Option.some.injEq] at built
    exact ⟨shared, rfl, built.symm⟩

/-- Successful scalar-DH recipe construction is tied to the exact optional source primitive output, with no public-key injectivity assumption. -/
theorem curve_source (joint : PqxdhJointIdentity.Primitives) (dh : PqxdhJointGapDh.DhInterface joint)
    (scalar : PqxdhJointGapDh.ScalarBytes) (peer : PqxdhJointIdentity.PeerEncoding)
    (actual : Rule source KemSK) (built : curveDh joint dh scalar peer = some actual) :
    ∃ shared, dh.dh scalar peer = some shared ∧ actual =
      ⟨[Value.bytes ⟨PqxdhRootTableInitialization.rootArray scalar⟩, Value.bytes ⟨PqxdhRootTableInitialization.rootArray peer⟩],
        Value.bytes ⟨PqxdhRootTableInitialization.rootArray shared⟩⟩ := by
  cases result : dh.dh scalar peer with
  | none => simp only [curveDh, result, Option.map_none] at built; cases built
  | some shared =>
    simp only [curveDh, result, Option.map_some, Option.some.injEq] at built
    exact ⟨shared, rfl, built.symm⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.components_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.components_bytes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.whole_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.whole_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.whole_derived' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.whole_derived

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.components_derived' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.components_derived

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.chain_derived' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.chain_derived

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.kem_derived' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.kem_derived

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.static_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.static_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.curve_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.curve_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.initial_derived' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.initial_derived
