-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHopGame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopSampler
/-! Exact distribution equality moves only the original independent World draws into context/selected order. The same complete keyed game then becomes the accepted selected-lineage game. This is the coordinator-specified EvalDistEq interface, with no extra root draw or loss. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt)
open RegistrationNativePlatformPublicAdapterLiveFsStartHop (Context worldOf counts sampleContext sampleWorld sample_world)
variable {ι : Type} {Other : OracleSpec ι} {Result : Type}

/-- The literal two-direction World game has exactly the prescribed root/opposite/start/lineage distribution. -/
theorem cells_lineage (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (count oppositeCount : Nat) (stop : Direction → Nat) (other : QueryImpl Other ProbComp)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + Other) Result)
    (ok : Result → Bool) (span : Direction → Result → Nat) (cands : Result → List RootOutput) :
    EvalDistEq
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.game source
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.cells (counts direction count oppositeCount))
        other work stop ok span cands)
      (do
        let context ← sampleContext oppositeCount
        let start ← $ᵗ RootOutput
        RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.game source start
          (otherImpl source direction context stop other) (simulateQ (route direction) work)
          count (stop direction) (restOk source direction context ok span cands) (span direction) cands) := by
  have ordered :
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.game source
        (sampleWorld direction count oppositeCount) other work stop ok span cands =
      (do
        let context ← sampleContext oppositeCount
        let start ← $ᵗ RootOutput
        RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.game source start
          (otherImpl source direction context stop other) (simulateQ (route direction) work)
          count (stop direction) (restOk source direction context ok span cands) (span direction) cands) := by
    unfold RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.game sampleWorld
    simp only [bind_assoc, pure_bind]
    apply congrArg (fun continuation : Context → ProbComp Bool => sampleContext oppositeCount >>= continuation)
    funext context
    apply congrArg (fun continuation : RootOutput → ProbComp Bool => ($ᵗ RootOutput) >>= continuation)
    funext start
    simpa only [RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.game,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply] using
        (selected_game source direction context start count stop other work ok span cands)
  rw [← ordered]
  exact EvalDistEq.bind_left (sample_world direction count oppositeCount).symm _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.cells_lineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.cells_lineage
