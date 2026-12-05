-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessWorldBlocked
/-! Exact byte conversion connects the original disclosure history to the world-side candidate list. Every aligned root-input block and every alias is retained by the unchanged original known-values function. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (Kind blockedOf)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt)

/-- Converting known source bytes to fixed vectors loses neither membership nor aliases. -/
theorem concrete_mem (value : RootOutput) (known : List RatchetChain) :
    RawCtxFreshChainCut.concreteChain value ∈ known ↔
      value ∈ known.map RawCtxSelectedQueryTrace.rootVector := by
  constructor
  · intro present
    exact List.mem_map.mpr ⟨_, present, RawCtxSelectedQueryTrace.rootVector_concrete value⟩
  · intro present
    obtain ⟨chain, found, same⟩ := List.mem_map.mp present
    rw [← same, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.concrete_rootVector]
    exact found

/-- Original byte freshness is exactly root/lineage exclusion together with target-key exclusion at production. -/
theorem world_fresh (source : FixedHkdfSha512NoSaltSource) (root : RootOutput) (kind : Kind)
    (position : Nat) (known : List RatchetChain) :
    RawCtxLiveLineage.FreshValues (blockedOf source kind (RawCtxFreshChainCut.concreteChain root) position) known ↔
      ¬ (root ∈ known.map RawCtxSelectedQueryTrace.rootVector ∨
        ∃ direction, ∃ earlier < directionSpan (kindDirection kind) position direction,
          chainAt source ((CellService.ofRoot source root).start direction) [] earlier ∈
            known.map RawCtxSelectedQueryTrace.rootVector) ∧
      CellService.keyAt source (CellService.ofRoot source root) (kindDirection kind, position) ∉
        known.map RawCtxSelectedQueryTrace.rootVector := by
  constructor
  · intro fresh
    constructor
    · rintro (rootKnown | ⟨direction, earlier, bounded, chainKnown⟩)
      · exact fresh _ ((world_blocked source root kind position _).mpr (Or.inr (Or.inl rfl)))
          ((concrete_mem root known).mpr rootKnown)
      · exact fresh _ ((world_blocked source root kind position _).mpr
          (Or.inr (Or.inr ⟨direction, earlier, bounded, rfl⟩))) ((concrete_mem _ known).mpr chainKnown)
    · intro keyKnown
      exact fresh _ ((world_blocked source root kind position _).mpr (Or.inl rfl))
        ((concrete_mem _ known).mpr keyKnown)
  · rintro ⟨chainsFresh, keyFresh⟩ value blocked found
    rcases (world_blocked source root kind position value).mp blocked with same | same | chain
    · subst value
      exact keyFresh ((concrete_mem _ known).mp found)
    · subst value
      exact chainsFresh (Or.inl ((concrete_mem _ known).mp found))
    · obtain ⟨direction, earlier, bounded, same⟩ := chain
      subst value
      exact chainsFresh (Or.inr ⟨direction, earlier, bounded, (concrete_mem _ known).mp found⟩)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.concrete_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.concrete_mem
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.world_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.world_fresh
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
