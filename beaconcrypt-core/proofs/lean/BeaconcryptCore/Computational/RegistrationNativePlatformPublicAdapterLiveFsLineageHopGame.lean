-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHopEvent
/-! Sampling only the selected eager list at a fixed original root/opposite context preserves the complete keyed World game exactly. This internal identity keeps the very same selected-list draw and makes no statement about reordering the literal two-direction World sampler. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt)
open RegistrationNativePlatformPublicAdapterLiveFsStartHop (Context worldOf)
variable {ι : Type} {Other : OracleSpec ι} {Result : Type}

/-- The fixed-context selected-list sampler is exactly the single-lineage game, without any draw reordering. -/
theorem selected_game (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (context : Context) (start : RootOutput) (count : Nat) (stop : Direction → Nat)
    (other : QueryImpl Other ProbComp)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + Other) Result)
    (ok : Result → Bool) (span : Direction → Result → Nat) (cands : Result → List RootOutput) :
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.game source
      ((fun cells : RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.Cells count =>
        worldOf direction context start cells.1) <$>
        RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.sampleCells count)
      other work stop ok span cands =
    RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.game source start
      (otherImpl source direction context stop other) (simulateQ (route direction) work)
      count (stop direction) (restOk source direction context ok span cands) (span direction) cands := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.game
    RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.game
  rw [map_eq_bind_pure_comp, bind_assoc]
  simp only [Function.comp_apply, pure_bind]
  congr 1
  funext cells
  rw [route_run]
  congr 1
  funext result
  exact event_lineage source direction context start cells.1 ok span cands result

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.selected_game' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.selected_game
