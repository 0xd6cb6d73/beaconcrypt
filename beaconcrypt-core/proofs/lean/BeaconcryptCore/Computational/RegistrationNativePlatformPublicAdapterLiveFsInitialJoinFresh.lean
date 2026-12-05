-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoinBlocks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessFreshness
/-! Initial byte freshness is exactly the unchanged world-side exclusion of the root, both initial chains and selected first message key. Membership preserves every alias and repeated value. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
open PqxdhJointKdfGame PqxdhSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource (initialBlocks)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (blockedOf)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness (world_fresh kindDirection directionSpan)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt)

/-- The original membership equivalence preserves the entire byte-freshness predicate. -/
theorem initial_fresh_blocked (source : FixedHkdfSha512NoSaltSource)
    (root : RatchetChain) (known : List RatchetChain) :
    RawCtxLiveLineage.FreshValues (initialBlocks source root) known ↔
      RawCtxLiveLineage.FreshValues (blockedOf source .server root 0) known := by
  unfold RawCtxLiveLineage.FreshValues
  simp_rw [initial_blocks_world]

/-- The same byte gate retains the world root, both initial lineages and exact selected key. -/
theorem initial_fresh_world (source : FixedHkdfSha512NoSaltSource)
    (root : RootOutput) (known : List RatchetChain) :
    RawCtxLiveLineage.FreshValues (initialBlocks source (RawCtxFreshChainCut.concreteChain root)) known ↔
      ¬ (root ∈ known.map RawCtxSelectedQueryTrace.rootVector ∨
        ∃ direction, ∃ earlier < 1,
          chainAt source ((CellService.ofRoot source root).start direction) [] earlier ∈
            known.map RawCtxSelectedQueryTrace.rootVector) ∧
      CellService.keyAt source (CellService.ofRoot source root) (.serverToBeacon, 0) ∉
        known.map RawCtxSelectedQueryTrace.rootVector := by
  rw [initial_fresh_blocked]
  simpa [kindDirection, directionSpan] using (world_fresh source root .server 0 known)

#guard_full_output_values initial_fresh_blocked includes [initial_blocks_world]
#guard_full_output_values initial_fresh_world includes [initial_fresh_blocked, world_fresh]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_fresh_blocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_fresh_blocked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_fresh_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_fresh_world

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
