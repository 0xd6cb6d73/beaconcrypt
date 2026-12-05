-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHopStart
/-! Literal sampler identities match the original INIT output and the prescribed two first-cell endpoints. Root, both starts and the randomized opposite prefix remain unchanged. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsStartHop (counts)

/-- Zero eager cells sample exactly the original independent initial chains. -/
theorem initial_cells_zero : CellService.cells (fun _ => 0) = CellService.initial := by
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

/-- The Server first-cell input has zero eager cells in both directions. -/
theorem initial_counts_zero : counts .serverToBeacon 0 0 = fun _ => 0 := by
  funext direction
  cases direction <;> rfl

/-- The Server first-cell output is the Beacon first-cell input with its opposite prefix retained. -/
theorem initial_counts_middle : counts .serverToBeacon 1 0 = counts .beaconToServer 0 1 := by
  funext direction
  cases direction <;> rfl

/-- The final prescribed world has one eager cell in each direction. -/
theorem initial_counts_one : counts .beaconToServer 1 1 = fun _ => 1 := by
  funext direction
  cases direction <;> rfl

#guard_full_output_values initial_cells_zero includes [bind_congr]
#guard_full_output_values initial_counts_zero includes [funext]
#guard_full_output_values initial_counts_middle includes [funext]
#guard_full_output_values initial_counts_one includes [funext]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_cells_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_cells_zero
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_counts_zero' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_counts_zero
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_counts_middle' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_counts_middle
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_counts_one' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_counts_one
