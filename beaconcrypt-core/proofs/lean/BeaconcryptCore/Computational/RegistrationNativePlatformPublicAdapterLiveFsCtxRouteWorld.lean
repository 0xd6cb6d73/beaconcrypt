-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService

/-! Truncating the selected eager table keeps the hidden root, both starts and the other lineage. Chain j reads only cells strictly before j, so every selected chain through the target depth is preserved. No event/span relation is assumed here. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt)

/-- Drop the selected cell and every later eager cell, retaining all other World fields. -/
def truncate (direction : Direction) (depth : Nat) (world : CellService.World) : CellService.World :=
  { world with cells := Function.update world.cells direction ((world.cells direction).take depth) }

private theorem chain_take (source : FixedHkdfSha512NoSaltSource) (start : RootOutput)
    (cells : List FullOutput) (depth index : Nat) (bounded : index ≤ depth) :
    chainAt source start (cells.take depth) index = chainAt source start cells index := by
  induction index generalizing depth with
  | zero => rfl
  | succ index ih =>
    have prior : index ≤ depth := by omega
    have within : index < depth := by omega
    simp only [chainAt, ih depth prior, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt within]

/-- Root, both starts and every other eager table are literally unchanged; the selected table is its actual prefix. -/
theorem truncate_fields (direction : Direction) (depth : Nat) (world : CellService.World) :
    (truncate direction depth world).root = world.root ∧
    (truncate direction depth world).start = world.start ∧
    (truncate direction depth world).cells direction = (world.cells direction).take depth ∧
    ∀ other, other ≠ direction → (truncate direction depth world).cells other = world.cells other := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [truncate, Function.update_self]
  · intro other different
    simp only [truncate, Function.update_of_ne different]

/-- Each selected lineage chain through the target depth reads only the retained prefix, including chain zero. -/
theorem event_truncate (source : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (direction : Direction) (depth index : Nat) (bounded : index ≤ depth) :
    chainAt source (world.start direction) ((truncate direction depth world).cells direction) index =
      chainAt source (world.start direction) (world.cells direction) index := by
  simpa only [truncate, Function.update_self] using chain_take source (world.start direction)
    (world.cells direction) depth index bounded

/-- Every chain of the other lineage is unchanged, with no depth restriction. -/
theorem truncate_other_chain (source : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (direction other : Direction) (depth index : Nat) (different : other ≠ direction) :
    chainAt source ((truncate direction depth world).start other)
      ((truncate direction depth world).cells other) index =
      chainAt source (world.start other) (world.cells other) index := by
  simp only [truncate, Function.update_of_ne different]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate_fields' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.event_truncate' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.event_truncate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate_other_chain' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate_other_chain
