-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInterface
import BeaconcryptCore.Computational.RawCtxLiveLineage
import BeaconcryptCore.Computational.PqxdhRootTableInitialization
/-! Direct byte-alias bookkeeping for current public-adapter disclosure replies. Identity and DH seeds are normalized to their actual 32 bytes, and a 192-byte root input contributes all six aligned components. Opaque KEM/ML objects and root reconstruction from disclosed components still require source-lineage and cryptographic treatment before this predicate can become complete target eligibility. No security conclusion or collision-freedom premise is introduced. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness
open RegistrationNativePlatformPublicAdapterLiveDisclosure
variable {KemSK : Type} {source : RegistrationNativeMldsa.Source}

/-- One actual aligned 32-byte component of the retained 192-byte source root input. -/
def rootInputBlock (input : pqxdh.RootKeyInput) (index : Fin 6) : RatchetChain :=
  ⟨⟨(input.bytes.val.drop (32 * index.val)).take 32, by
    simp only [List.length_take, List.length_drop, Array.length_eq, UScalar.ofNatCore_val_eq]
    omega⟩⟩

/-- The exact byte value is recorded independently of the owner, field name, direction, or sequence label. -/
def recordValues : Option (Secret source KemSK) → List RatchetChain
  | some (.chain value) => [value]
  | some (.material value) => [⟨value.key.bytes⟩]
  | some (.identity seed) | some (.dh seed) => [⟨PqxdhRootTableInitialization.rootArray seed⟩]
  | some (.rootInput input) => (List.finRange 6).map (rootInputBlock input)
  | _ => []

def known (prior : List RatchetChain) (history : History source KemSK) : List RatchetChain :=
  prior ++ history.observations.flatMap (fun entry => recordValues entry.2.2)

def RecordFresh (blocked prior : List RatchetChain) (history : History source KemSK) : Prop :=
  RawCtxLiveLineage.FreshValues blocked (known prior history)

theorem fresh_tick (blocked prior : List RatchetChain) (history : History source KemSK) :
    RecordFresh blocked prior (tick history) ↔ RecordFresh blocked prior history := Iff.rfl

theorem known_note (prior : List RatchetChain) (history : History source KemSK)
    (request : Request) (reply : Option (Secret source KemSK)) :
    known prior (note request reply history) = known prior history ++ recordValues reply := by
  simp [known, note, List.append_assoc]

/-- Earlier disclosures remain forbidden after later erasure, rejection, or owner changes. -/
theorem fresh_note (blocked prior : List RatchetChain) (history : History source KemSK)
    (request : Request) (reply : Option (Secret source KemSK)) :
    RecordFresh blocked prior (note request reply history) ↔
      RecordFresh blocked prior history ∧ RawCtxLiveLineage.FreshValues blocked (recordValues reply) := by
  exact (congrArg (RawCtxLiveLineage.FreshValues blocked) (known_note prior history request reply)).to_iff.trans
    (RawCtxLiveLineage.freshValues_append blocked (known prior history) (recordValues reply))

/-- A later current chain is compatible with earlier record-material freshness exactly when its actual bytes are outside the forbidden set. -/
theorem later_chain (blocked prior : List RatchetChain) (history : History source KemSK)
    (request : Request) (value : RatchetChain) :
    RecordFresh blocked prior (note request (some (.chain value)) history) ↔
      RecordFresh blocked prior history ∧ value ∉ blocked := by
  rw [fresh_note]
  simp [recordValues, RawCtxLiveLineage.FreshValues]
  aesop

/-- A target-key alias disclosed under any other owner, field, direction, or sequence invalidates freshness. -/
theorem material_alias_not_fresh (blocked prior : List RatchetChain) (history : History source KemSK)
    (request : Request) (value : RatchetMaterial) (blockedKey : (⟨value.key.bytes⟩ : RatchetChain) ∈ blocked) :
    ¬ RecordFresh blocked prior (note request (some (.material value)) history) := by
  rw [fresh_note]
  exact fun fresh => fresh.2 _ blockedKey (List.mem_singleton_self _)

/-- A rejected read retains previous freshness and still remains present in chronological history. -/
theorem rejected_fresh (blocked prior : List RatchetChain) (history : History source KemSK) (request : Request) :
    RecordFresh blocked prior (note request none history) ↔ RecordFresh blocked prior history := by
  rw [fresh_note]
  simp [recordValues, RawCtxLiveLineage.FreshValues]

/-- The actual source lineage includes every ancestor, so revealing one invalidates record freshness after any owner-labelled read. -/
theorem ancestor_not_fresh {Atom : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (roots : Atom → RatchetChain)
    (input ancestor : RawCtxSourceChainHandles.Chain Atom)
    (present : ancestor ∈ RawCtxLiveLineage.lineage input) (prior : List RatchetChain)
    (history : History source KemSK) (request : Request) :
    ¬ RecordFresh (RawCtxLiveLineage.forbidden crypto roots input) prior
      (note request (some (.chain (RawCtxSourceChainHandles.chainOf crypto roots ancestor))) history) := by
  rw [later_chain]
  exact fun fresh => fresh.2 (RawCtxLiveLineage.ancestor_forbidden crypto roots input ancestor present)

/-- The target skipped key invalidates freshness even when it was disclosed under an alias request. -/
theorem target_material_not_fresh {Atom : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (roots : Atom → RatchetChain)
    (input : RawCtxSourceChainHandles.Chain Atom) (prior : List RatchetChain)
    (history : History source KemSK) (request : Request) :
    ¬ RecordFresh (RawCtxLiveLineage.forbidden crypto roots input) prior
      (note request (some (.material (RawCtxSourceChainHandles.materialOf crypto roots input))) history) :=
  material_alias_not_fresh _ _ _ _ _ (RawCtxLiveLineage.material_key_forbidden crypto roots input)

-- Owner, direction, sequence, and token fields retain distinct constructors.
#guard !(decide ((RecordOwner.serverPeer 7#u64) = RecordOwner.beacon 7))
#guard !(decide (Request.sendChain (.beacon 2) = Request.receiveChain (.beacon 2)))
#guard !(decide (Request.skipped (.beacon 2) 3#u64 = Request.skipped (.beacon 2) 4#u64))
#guard !(decide (Request.tokenRoot 7 = Request.tokenInput 7))

/-- Exact component normalization keeps the actual source byte slice. -/
theorem rootInputBlock_bytes (input : pqxdh.RootKeyInput) (index : Fin 6) :
    (rootInputBlock input index).bytes.val = (input.bytes.val.drop (32 * index.val)).take 32 := rfl

/-- Identity seeds are not treated as a separate key namespace when their bytes alias a target. -/
theorem identity_alias_not_fresh (blocked prior : List RatchetChain) (history : History source KemSK)
    (request : Request) (seed : PqxdhJointIdentity.IdentitySeed)
    (blockedSeed : (⟨PqxdhRootTableInitialization.rootArray seed⟩ : RatchetChain) ∈ blocked) :
    ¬ RecordFresh blocked prior (note request (some (.identity seed)) history) := by
  exact fun fresh => ((fresh_note blocked prior history request (some (.identity seed))).mp fresh).2
    _ blockedSeed (List.mem_singleton_self _)

/-- A disclosed DH scalar with target/ancestor bytes invalidates freshness regardless of its source field type. -/
theorem dh_alias_not_fresh (blocked prior : List RatchetChain) (history : History source KemSK)
    (request : Request) (scalar : PqxdhJointGapDh.ScalarBytes)
    (blockedScalar : (⟨PqxdhRootTableInitialization.rootArray scalar⟩ : RatchetChain) ∈ blocked) :
    ¬ RecordFresh blocked prior (note request (some (.dh scalar)) history) := by
  exact fun fresh => ((fresh_note blocked prior history request (some (.dh scalar))).mp fresh).2
    _ blockedScalar (List.mem_singleton_self _)

/-- Every aligned root-input component participates in direct byte-alias rejection. Root reconstruction is an additional obligation. -/
theorem input_component_not_fresh (blocked prior : List RatchetChain) (history : History source KemSK)
    (request : Request) (input : pqxdh.RootKeyInput) (index : Fin 6)
    (blockedComponent : rootInputBlock input index ∈ blocked) :
    ¬ RecordFresh blocked prior (note request (some (.rootInput input)) history) := by
  exact fun fresh => ((fresh_note blocked prior history request (some (.rootInput input))).mp fresh).2
    _ blockedComponent (List.mem_map.mpr ⟨index, List.mem_finRange index, rfl⟩)

/-- One selected reply contributes at most six explicit 32-byte values to this direct-alias ledger; opaque-object reconstruction is accounted separately. -/
theorem recordValues_bound (reply : Option (Secret source KemSK)) : (recordValues reply).length ≤ 6 := by
  cases reply with
  | none => simp [recordValues]
  | some value => cases value <;> simp [recordValues]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.fresh_tick' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.fresh_tick
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known_note' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known_note
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.fresh_note' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.fresh_note
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.later_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.later_chain
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.material_alias_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.material_alias_not_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.rejected_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.rejected_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.ancestor_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.ancestor_not_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.target_material_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.target_material_not_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.rootInputBlock_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.rootInputBlock_bytes
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.identity_alias_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.identity_alias_not_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.dh_alias_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.dh_alias_not_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.input_component_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.input_component_not_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.recordValues_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.recordValues_bound
