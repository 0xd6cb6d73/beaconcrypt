-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSourceDecode
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessWorldBlocked
/-! The initial byte-blocked set is the original Server position-zero blocked set. Its world rendering retains the selected message key, root and both initial chains, including equal-byte aliases. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
open PqxdhJointKdfGame PqxdhSecretInputKdf
open RawCtxSourceChainHandles RawCtxSourceLineagePositions
open RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource (initialBlocks)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (blockedOf sendOriginOf)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness (blocked_inputs world_blocked kindDirection directionSpan)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt)

/-- Initial byte freshness blocks exactly the existing Server position-zero values. -/
theorem initial_blocks_world (source : FixedHkdfSha512NoSaltSource) (root value : RatchetChain) :
    value ∈ initialBlocks source root ↔ value ∈ blockedOf source .server root 0 := by
  simpa [initialBlocks, sendOriginOf, inputAt, or_assoc, or_comm, or_left_comm] using
    (blocked_inputs source .server root value 0).symm

/-- The same blocked values are the actual world key, root and both initial lineage starts. -/
theorem initial_blocks_world_key (source : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (value : RatchetChain) :
    value ∈ initialBlocks source (RawCtxFreshChainCut.concreteChain root) ↔
      value = RawCtxFreshChainCut.concreteChain
        (CellService.keyAt source (CellService.ofRoot source root) (.serverToBeacon, 0)) ∨
      value = RawCtxFreshChainCut.concreteChain root ∨
      ∃ direction, value = RawCtxFreshChainCut.concreteChain ((CellService.ofRoot source root).start direction) := by
  rw [initial_blocks_world]
  simpa [kindDirection, directionSpan, chainAt] using
    (world_blocked source root .server 0 value)

#guard_full_output_values initial_blocks_world includes [blocked_inputs]
#guard_full_output_values initial_blocks_world_key includes [initial_blocks_world, world_blocked]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_blocks_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_blocks_world
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_blocks_world_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_blocks_world_key

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
