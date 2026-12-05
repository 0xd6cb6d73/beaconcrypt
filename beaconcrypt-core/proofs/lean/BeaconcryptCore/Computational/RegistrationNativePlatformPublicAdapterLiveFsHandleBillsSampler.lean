-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBillsLine
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopSampler

/-! Actual outer World-sampler coin bills. The context with one opposite cell and the independently sampled selected start cost 172 queries, separately from the conditional fixed-lineage bill and the original physical/preparation prefix. The original complete World sampler also retains every requested eager cell. -/
open CoreModels OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsStartHop (Context sampleContext sampleWorld worldOf sample_context_queries)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (sampleCells sampleCells_queries)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (World)

theorem outer_context_start_queries :
    ((do
      let context ← sampleContext 1
      let start ← $ᵗ RootOutput
      pure (context, start)) : ProbComp (Context × RootOutput)).IsTotalQueryBound 172 := by
  have rest : ∀ context : Context,
      ((do
        let start ← $ᵗ RootOutput
        pure (context, start)) : ProbComp (Context × RootOutput)).IsTotalQueryBound (32 + 0) := by
    intro context
    exact isTotalQueryBound_bind (CtxComputationalSecurity.uniformFixedBytes_isTotalQueryBound 32)
      (fun start => by trivial)
  exact (isTotalQueryBound_bind (sample_context_queries 1) rest).mono (by omega)

theorem sample_world_queries (direction : Direction) (selected other : Nat) :
    (sampleWorld direction selected other).IsTotalQueryBound (96 + 76 * other + 76 * selected) := by
  unfold sampleWorld
  have rest : ∀ context : Context,
      ((do
        let start ← $ᵗ RootOutput
        let cells ← sampleCells selected
        pure (worldOf direction context start cells.1)) : ProbComp World).IsTotalQueryBound (32 + (76 * selected + 0)) := by
    intro context
    exact isTotalQueryBound_bind (CtxComputationalSecurity.uniformFixedBytes_isTotalQueryBound 32)
      (fun start => isTotalQueryBound_bind (sampleCells_queries selected) (fun cells => by trivial))
  exact (isTotalQueryBound_bind (sample_context_queries other) rest).mono (by omega)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.outer_context_start_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.outer_context_start_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.outer_context_start_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.sample_context_queries,
  BeaconcryptCore.Computational.CtxComputationalSecurity.uniformFixedBytes_isTotalQueryBound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.sample_world_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.sample_world_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.sample_world_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.sample_context_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.sampleCells_queries]
