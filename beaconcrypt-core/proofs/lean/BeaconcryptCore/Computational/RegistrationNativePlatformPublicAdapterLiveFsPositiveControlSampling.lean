-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlWorld
/-! The already chosen control world is supported by the literal stage-two sampler. Root, starts and both length-indexed eager lists retain their original draw order and complete full-output slots. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (Cells sampleCells)

set_option maxRecDepth 1024 in
private theorem sampleCells_append_supported {count : Nat} (prior : Cells count)
    (supported : prior ∈ support (sampleCells count)) (last : FullOutput) :
    (⟨prior.val ++ [last], by simp [prior.property]⟩ : Cells (count + 1)) ∈
      support (sampleCells (count + 1)) := by
  rw [sampleCells]
  refine (mem_support_bind_iff _ _ _).2 ⟨prior, supported, ?_⟩
  refine (mem_support_bind_iff ($ᵗ FullOutput)
    (fun output : FullOutput => pure (⟨prior.val ++ [output], by simp [prior.property]⟩ : Cells (count + 1)))
    (⟨prior.val ++ [last], by simp [prior.property]⟩ : Cells (count + 1))).2
    ⟨last, mem_support_uniformSample FullOutput, ?_⟩
  exact (mem_support_pure_iff _ _).2 rfl

attribute [local irreducible] sampleCells

private theorem cells_empty_supported :
    (⟨[], rfl⟩ : Cells 0) ∈ support (sampleCells 0) := by
  simp [sampleCells]

private theorem cells_one_supported (output : FullOutput) :
    (⟨[output], rfl⟩ : Cells 1) ∈ support (sampleCells 1) := by
  exact sampleCells_append_supported (⟨[], rfl⟩ : Cells 0) cells_empty_supported output

private theorem cells_three_supported (first second third : FullOutput) :
    (⟨[first, second, third], rfl⟩ : Cells 3) ∈ support (sampleCells 3) := by
  exact sampleCells_append_supported (⟨[first, second], rfl⟩ : Cells 2)
    (sampleCells_append_supported (⟨[first], rfl⟩ : Cells 1) (cells_one_supported first) second) third

private theorem control_initial_supported :
    (⟨controlWord 1, fun _ => controlWord 1, fun _ => []⟩ : CellService.World) ∈
      support CellService.initial := by
  rw [CellService.initial, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.initial]
  refine (mem_support_bind_iff _ _ _).2 ⟨controlWord 1, mem_support_uniformSample RootOutput,
    (mem_support_bind_iff _ _ _).2 ⟨controlWord 1, mem_support_uniformSample RootOutput,
      (mem_support_bind_iff _ _ _).2 ⟨controlWord 1, mem_support_uniformSample RootOutput, ?_⟩⟩⟩
  apply (mem_support_pure_iff _ _).2
  congr 1
  funext direction
  cases direction <;> rfl

private theorem sampled_cells_supported (counts : Direction → Nat)
    (server : Cells (counts .serverToBeacon)) (beacon : Cells (counts .beaconToServer))
    (server_supported : server ∈ support (sampleCells (counts .serverToBeacon)))
    (beacon_supported : beacon ∈ support (sampleCells (counts .beaconToServer))) :
    (⟨controlWord 1, fun _ => controlWord 1,
      fun d => match d with | .serverToBeacon => server.val | .beaconToServer => beacon.val⟩ : CellService.World) ∈
      support (CellService.cells counts) := by
  rw [CellService.cells, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.cells]
  refine (mem_support_bind_iff _ _ _).2
    ⟨(⟨controlWord 1, fun _ => controlWord 1, fun _ => []⟩ : CellService.World), control_initial_supported,
      (mem_support_bind_iff _ _ _).2 ⟨server, server_supported,
        (mem_support_bind_iff _ _ _).2 ⟨beacon, beacon_supported, ?_⟩⟩⟩
  exact (mem_support_pure_iff _ _).2 rfl

/-- The explicit control world occurs in the original stage-two sampler, in either selected direction. -/
theorem controlWorld_supported (direction : Direction) :
    controlWorld direction ∈ support (CellService.cells (fun other => if other = direction then 3 else 1)) := by
  cases direction with
  | beaconToServer =>
    convert sampled_cells_supported (fun other => if other = Direction.beaconToServer then 3 else 1)
      ⟨[controlCell 1], rfl⟩ ⟨[controlCell 1, controlCell 1, controlCell 0], rfl⟩
      (cells_one_supported _) (cells_three_supported _ _ _) using 1
    exact congrArg (fun cells : Direction → List FullOutput =>
      (⟨controlWord 1, fun _ => controlWord 1, cells⟩ : CellService.World))
      (funext (fun other => by cases other <;> rfl))
  | serverToBeacon =>
    convert sampled_cells_supported (fun other => if other = Direction.serverToBeacon then 3 else 1)
      ⟨[controlCell 1, controlCell 1, controlCell 0], rfl⟩ ⟨[controlCell 1], rfl⟩
      (cells_three_supported _ _ _) (cells_one_supported _) using 1
    exact congrArg (fun cells : Direction → List FullOutput =>
      (⟨controlWord 1, fun _ => controlWord 1, cells⟩ : CellService.World))
      (funext (fun other => by cases other <;> rfl))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlWorld_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlWorld_supported
