-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCellCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopSampler
/-! The original independent-initializer sampler is exactly the zero-cell world, and the two prescribed first-cell hops compose to one eager cell in each direction. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsStartHop (counts)

/-- Sampling no eager cells retains exactly the original independently sampled initializer world. -/
theorem cells_zero : CellService.cells (fun _ => 0) = CellService.initial := by
  change RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.cells (fun _ => 0) =
    RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.initial
  simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.cells,
    RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.initial,
    RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.sampleCells, bind_assoc, pure_bind]
  refine bind_congr (fun root => bind_congr (fun first => bind_congr (fun second => ?_)))
  apply congrArg (pure : CellService.World → ProbComp CellService.World)
  congr 1
  funext direction
  cases direction <;> rfl

/-- The first prescribed input has zero eager cells in both directions. -/
theorem counts_zero : counts .serverToBeacon 0 0 = fun _ => 0 := by
  funext direction
  cases direction <;> rfl

/-- The first hop's output is precisely the second hop's input, including the already randomized opposite cell. -/
theorem counts_middle : counts .serverToBeacon 1 0 = counts .beaconToServer 0 1 := by
  funext direction
  cases direction <;> rfl

/-- The second prescribed output has one eager cell in both directions. -/
theorem counts_one : counts .beaconToServer 1 1 = fun _ => 1 := by
  funext direction
  cases direction <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.cells_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.cells_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.counts_zero' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.counts_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.counts_middle' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.counts_middle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.counts_one' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.counts_one
