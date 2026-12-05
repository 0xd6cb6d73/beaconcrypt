-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessRoles
/-! The finite original blocked set consists of the selected message key, all directional inputs through the test, the root and both initializer halves. Membership preserves repeated or equal byte values; it does not require distinct inputs or outputs. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhOrderedChainHybrids
open RawCtxSourceChainHandles RawCtxSourceLineagePositions
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (Kind sendOriginOf blockedOf)
open RegistrationNativePlatformPublicAdapterLiveFsCellService

/-- Advancing an input adds exactly its finite directional predecessors to its initial ancestors. -/
theorem lineage_inputs (source : FixedHkdfSha512NoSaltSource) (origin : Chain RatchetChain)
    (position : Nat) (value : RatchetChain) :
    value ∈ (RawCtxLiveLineage.lineage (inputAt origin position)).map (chainOf source id) ↔
      value ∈ (RawCtxLiveLineage.lineage origin).map (chainOf source id) ∨
        ∃ earlier ≤ position, value = chainOf source id (inputAt origin earlier) := by
  induction position with
  | zero =>
    constructor
    · exact Or.inl
    · rintro (present | ⟨earlier, bounded, rfl⟩)
      · exact present
      · have zero : earlier = 0 := Nat.le_zero.mp bounded
        subst earlier
        exact List.mem_map.mpr ⟨origin, RawCtxLiveLineage.self_mem origin, rfl⟩
  | succ position ih =>
    simp only [inputAt, RawCtxLiveLineage.lineage, List.map_cons, List.mem_cons, ih]
    constructor
    · rintro (same | initial | ⟨earlier, bounded, same⟩)
      · exact Or.inr ⟨position + 1, Nat.le_refl _, same⟩
      · exact Or.inl initial
      · exact Or.inr ⟨earlier, Nat.le_trans bounded (Nat.le_succ _), same⟩
    · rintro (initial | ⟨earlier, bounded, same⟩)
      · exact Or.inr (Or.inl initial)
      · rcases Nat.eq_or_lt_of_le bounded with last | before
        · subst earlier
          exact Or.inl same
        · exact Or.inr (Or.inr ⟨earlier, Nat.le_of_lt_succ before, same⟩)

/-- The original blocked membership retains the exact target key, root, both halves and all tested input depths. -/
theorem blocked_inputs (source : FixedHkdfSha512NoSaltSource) (kind : Kind) (root value : RatchetChain)
    (position : Nat) :
    value ∈ blockedOf source kind root position ↔
      value = chainOf source id (.first (inputAt (sendOriginOf kind root) position)) ∨
      value = root ∨ value = chainOf source id (.initialFirst (.root root)) ∨
      value = chainOf source id (.initialSecond (.root root)) ∨
      ∃ earlier ≤ position, value = chainOf source id (inputAt (sendOriginOf kind root) earlier) := by
  simp only [blockedOf, RawCtxLiveLineage.forbidden, RawCtxLiveLineage.lineage, List.map_cons,
    List.mem_append, List.mem_cons, lineage_inputs]
  cases kind <;>
    simp only [sendOriginOf, RawCtxLiveLineage.lineage, List.map_cons, List.map_nil,
      List.mem_cons]
  all_goals
    have rooted : chainOf source id (.root root) = root := rfl
    simp only [List.not_mem_nil, or_false, rooted]
    aesop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.lineage_inputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.lineage_inputs
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.blocked_inputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.blocked_inputs
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
