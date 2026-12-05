-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessMembership
/-! At production the original blocked list is exactly the world root, both initial halves, all tested directional chains and the target message key. This is an equality of membership predicates, so aliases are retained. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt)

/-- The tested direction includes every chain through its depth; the other includes its initial half. -/
def directionSpan (tested : Direction) (position : Nat) (direction : Direction) : Nat :=
  if direction = tested then position + 1 else 1

/-- The two directional spans include exactly both starts and the tested direction's finite prefix. -/
theorem span_membership (chains : Direction → Nat → RatchetChain) (tested : Direction)
    (position : Nat) (value : RatchetChain) :
    (∃ direction, ∃ earlier < directionSpan tested position direction, value = chains direction earlier) ↔
      value = chains .serverToBeacon 0 ∨ value = chains .beaconToServer 0 ∨
        ∃ earlier ≤ position, value = chains tested earlier := by
  constructor
  · rintro ⟨direction, earlier, bounded, same⟩
    by_cases selected : direction = tested
    · subst direction
      exact Or.inr (Or.inr ⟨earlier, by simpa [directionSpan] using bounded, same⟩)
    · have zero : earlier = 0 := by simpa [directionSpan, selected] using bounded
      subst earlier
      cases direction with
      | serverToBeacon => exact Or.inl same
      | beaconToServer => exact Or.inr (Or.inl same)
  · rintro (same | same | ⟨earlier, bounded, same⟩)
    · refine ⟨.serverToBeacon, 0, ?_, same⟩
      unfold directionSpan
      split <;> omega
    · refine ⟨.beaconToServer, 0, ?_, same⟩
      unfold directionSpan
      split <;> omega
    · exact ⟨tested, earlier, by simpa [directionSpan] using bounded, same⟩

/-- The production world and original byte witness block the same values, including the target key. -/
theorem world_blocked (source : FixedHkdfSha512NoSaltSource) (root : RootOutput) (kind : Kind)
    (position : Nat) (value : RatchetChain) :
    value ∈ blockedOf source kind (RawCtxFreshChainCut.concreteChain root) position ↔
      value = RawCtxFreshChainCut.concreteChain (CellService.keyAt source (CellService.ofRoot source root)
        (kindDirection kind, position)) ∨ value = RawCtxFreshChainCut.concreteChain root ∨
      ∃ direction, ∃ earlier < directionSpan (kindDirection kind) position direction,
        value = RawCtxFreshChainCut.concreteChain
          (chainAt source ((CellService.ofRoot source root).start direction) [] earlier) := by
  rw [blocked_inputs, ← (production_selected source root kind position).2]
  have chains : ∀ earlier, chainOf source id
      (inputAt (sendOriginOf kind (RawCtxFreshChainCut.concreteChain root)) earlier) =
      RawCtxFreshChainCut.concreteChain
        (chainAt source ((CellService.ofRoot source root).start (kindDirection kind)) [] earlier) :=
    fun earlier => (production_selected source root kind earlier).1.symm
  have first := production_start source root .server
  have second := production_start source root .beacon
  simp only [sendOriginOf, kindDirection] at first second
  rw [← first, ← second]
  simp only [chains, kindDirection]
  rw [span_membership]
  simp only [chainAt]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.directionSpan' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.directionSpan
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.span_membership' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.span_membership
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.world_blocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.world_blocked
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
