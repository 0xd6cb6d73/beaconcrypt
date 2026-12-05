-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessProduction
/-! Each original birth role sends on its actual initializer half. The pure production world uses the same half, so the selected chain and target message key keep their original byte values. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (Kind sendOriginOf)
open RegistrationNativePlatformPublicAdapterLiveFsCellService

/-- A Server birth sends on first32 and a Beacon birth sends on second32. -/
def kindDirection : Kind → Direction
  | .server => .serverToBeacon
  | .beacon => .beaconToServer

/-- The world's directional start is exactly the original role's source initializer half. -/
theorem production_start (source : FixedHkdfSha512NoSaltSource) (root : RootOutput) (kind : Kind) :
    RawCtxFreshChainCut.concreteChain ((CellService.ofRoot source root).start (kindDirection kind)) =
      chainOf source id (sendOriginOf kind (RawCtxFreshChainCut.concreteChain root)) := by
  have bytes := congrArg Subtype.val (RawCtxSelectedQueryTrace.rootVector_concrete root)
  change PqxdhRefinement.absBytes (RawCtxFreshChainCut.concreteChain root).bytes = root.toList at bytes
  cases kind <;>
    simp only [CellService.ofRoot, CellService.halves, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.halves,
      kindDirection, sendOriginOf, chainOf, id_eq, bytes]
  all_goals rfl

/-- The selected production chain and key have the same source lineage for either role. -/
theorem production_selected (source : FixedHkdfSha512NoSaltSource) (root : RootOutput) (kind : Kind)
    (position : Nat) :
    RawCtxFreshChainCut.concreteChain
      (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.chainAt source
        ((CellService.ofRoot source root).start (kindDirection kind)) [] position) =
      chainOf source id (inputAt (sendOriginOf kind (RawCtxFreshChainCut.concreteChain root)) position) ∧
    RawCtxFreshChainCut.concreteChain (CellService.keyAt source (CellService.ofRoot source root)
      (kindDirection kind, position)) =
      chainOf source id (.first (inputAt (sendOriginOf kind (RawCtxFreshChainCut.concreteChain root)) position)) := by
  have start := congrArg RawCtxSelectedQueryTrace.rootVector (production_start source root kind)
  simp only [RawCtxSelectedQueryTrace.rootVector_concrete] at start
  constructor
  · rw [start]
    exact production_chain source _ position
  · change RawCtxFreshChainCut.concreteChain ((material
        (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt source
          ((CellService.ofRoot source root).start (kindDirection kind)) [] position)).1) = _
    rw [start]
    exact production_key source _ position

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.kindDirection' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.kindDirection
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.production_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.production_start
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.production_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.production_selected
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
