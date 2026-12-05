-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness
/-! The finite actual target lineage generates its exact initial-domain and message-domain source dependency edges. Any disclosed ancestor derives the target key through those edges; later descendants are not given backward edges. Actual byte aliases use the same knowledge atoms independently of owner or direction labels. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionLineage
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge (Value Rule Derivable)
open RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction (chain initial)
open RawCtxSourceChainHandles (Chain chainOf)
open RawCtxLiveLineage (lineage)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

noncomputable def edge (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) : Chain RatchetChain → Option (Rule source KemSK)
  | .root _ => none
  | .initialFirst parent => some (initial crypto false parent)
  | .initialSecond parent => some (initial crypto true parent)
  | .first parent => some (chain crypto false parent)
  | .next parent => some (chain crypto true parent)

noncomputable def rules (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (target : Chain RatchetChain) : List (Rule source KemSK) :=
  (lineage target).filterMap (edge crypto)

/-- The actual target dependency DAG has at most one concrete source edge per node in its finite lineage. -/
theorem rules_length (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (target : Chain RatchetChain) :
    (rules (source := source) (KemSK := KemSK) crypto target).length ≤ (lineage target).length :=
  List.length_filterMap_le _ _

private theorem derive_within (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (outer target ancestor : Chain RatchetChain) (known : List (Value source KemSK))
    (included : target ∈ lineage outer) (prior : ancestor ∈ lineage target)
    (exposed : Derivable (rules crypto outer) known (Value.bytes (chainOf crypto id ancestor))) :
    Derivable (rules crypto outer) known (Value.bytes (chainOf crypto id target)) := by
  induction target with
  | root root =>
    have same : ancestor = .root root := List.mem_singleton.mp prior
    subst ancestor
    exact exposed
  | initialFirst parent ih =>
    rcases List.mem_cons.mp prior with same | earlier
    · subst ancestor; exact exposed
    · have parentIn : parent ∈ lineage outer :=
        (RawCtxLiveLineage.ancestor_subset outer (.initialFirst parent) included)
          (List.mem_cons_of_mem _ (RawCtxLiveLineage.self_mem parent))
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.initial_derived crypto false parent
        (rules crypto outer) known
        (List.mem_filterMap.mpr ⟨.initialFirst parent, included, rfl⟩) (ih parentIn earlier)
  | initialSecond parent ih =>
    rcases List.mem_cons.mp prior with same | earlier
    · subst ancestor; exact exposed
    · have parentIn : parent ∈ lineage outer :=
        (RawCtxLiveLineage.ancestor_subset outer (.initialSecond parent) included)
          (List.mem_cons_of_mem _ (RawCtxLiveLineage.self_mem parent))
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.initial_derived crypto true parent
        (rules crypto outer) known
        (List.mem_filterMap.mpr ⟨.initialSecond parent, included, rfl⟩) (ih parentIn earlier)
  | first parent ih =>
    rcases List.mem_cons.mp prior with same | earlier
    · subst ancestor; exact exposed
    · have parentIn : parent ∈ lineage outer :=
        (RawCtxLiveLineage.ancestor_subset outer (.first parent) included)
          (List.mem_cons_of_mem _ (RawCtxLiveLineage.self_mem parent))
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.chain_derived crypto false parent
        (rules crypto outer) known
        (List.mem_filterMap.mpr ⟨.first parent, included, rfl⟩) (ih parentIn earlier)
  | next parent ih =>
    rcases List.mem_cons.mp prior with same | earlier
    · subst ancestor; exact exposed
    · have parentIn : parent ∈ lineage outer :=
        (RawCtxLiveLineage.ancestor_subset outer (.next parent) included)
          (List.mem_cons_of_mem _ (RawCtxLiveLineage.self_mem parent))
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.chain_derived crypto true parent
        (rules crypto outer) known
        (List.mem_filterMap.mpr ⟨.next parent, included, rfl⟩) (ih parentIn earlier)

/-- An actual finite input ancestor suffices to reconstruct the selected record key using only its actual initial-domain and message-domain source edges. -/
theorem ancestor_key (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (input ancestor : Chain RatchetChain) (known : List (Value source KemSK))
    (prior : ancestor ∈ lineage input)
    (exposed : Derivable (rules crypto (.first input)) known (Value.bytes (chainOf crypto id ancestor))) :
    Derivable (rules crypto (.first input)) known (Value.bytes (chainOf crypto id (.first input))) :=
  derive_within crypto (.first input) (.first input) ancestor known
    (RawCtxLiveLineage.self_mem _) (List.mem_cons_of_mem _ prior) exposed

/-- Root/chain reconstruction is stronger than direct equality with the final message key. No disjoint-root or byte-injectivity premise is required. -/
theorem root_key (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (input : Chain RatchetChain) (root : RatchetChain) (known : List (Value source KemSK))
    (prior : Chain.root root ∈ lineage input)
    (exposed : Derivable (rules crypto (.first input)) known (Value.bytes root)) :
    Derivable (rules crypto (.first input)) known (Value.bytes (chainOf crypto id (.first input))) :=
  ancestor_key crypto input (.root root) known prior exposed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionLineage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionLineage.rules_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionLineage.rules_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionLineage.ancestor_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionLineage.ancestor_key

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionLineage.root_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionLineage.root_key
