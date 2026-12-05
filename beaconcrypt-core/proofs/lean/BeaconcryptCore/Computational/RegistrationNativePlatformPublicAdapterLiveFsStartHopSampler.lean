-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopProduction
/-! The actual two-direction World sampler is the same root, opposite-lineage context and independent selected start/cells in a different sampling order. Only distribution-preserving independent sampler commutations are used. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhOrderedChainHybrids RawCtxSelectedParentEntry
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (sampleCells)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (World)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- Selected and unchanged opposite eager-prefix counts. -/
def counts (direction : Direction) (selected other : Nat) : Direction → Nat :=
  fun query => if query = direction then selected else other

/-- The root and complete opposite lineage are sampled without the hidden selected start. -/
noncomputable def sampleContext (other : Nat) : ProbComp Context := do
  let root ← $ᵗ RootOutput
  let start ← $ᵗ RootOutput
  let cells ← sampleCells other
  pure (root, start, cells.1)

/-- The World sampler written in context/selected order for the core instance. -/
noncomputable def sampleWorld (direction : Direction) (selected other : Nat) : ProbComp World := do
  let context ← sampleContext other
  let start ← $ᵗ RootOutput
  let cells ← sampleCells selected
  pure (worldOf direction context start cells.1)

/-- The literal source ordering of the two starts and two eager prefixes. -/
def partsWorld (root serverStart beaconStart : RootOutput) (serverCells beaconCells : List FullOutput) : World :=
  ⟨root, (fun | .serverToBeacon => serverStart | .beaconToServer => beaconStart),
    (fun | .serverToBeacon => serverCells | .beaconToServer => beaconCells)⟩

/-- The Server-selected context reconstructs the exact original directional World. -/
theorem worldOf_server (root serverStart beaconStart : RootOutput) (serverCells beaconCells : List FullOutput) :
    worldOf .serverToBeacon (root, beaconStart, beaconCells) serverStart serverCells =
      partsWorld root serverStart beaconStart serverCells beaconCells := by
  unfold worldOf partsWorld
  congr 1 <;> funext direction <;> cases direction <;> rfl

/-- The Beacon-selected context reconstructs the same exact source World ordering. -/
theorem worldOf_beacon (root serverStart beaconStart : RootOutput) (serverCells beaconCells : List FullOutput) :
    worldOf .beaconToServer (root, serverStart, serverCells) beaconStart beaconCells =
      partsWorld root serverStart beaconStart serverCells beaconCells := by
  unfold worldOf partsWorld
  congr 1 <;> funext direction <;> cases direction <;> rfl

/-- Context/selected sampling is exactly the original two-direction World distribution. -/
theorem sample_world (direction : Direction) (selected other : Nat) :
    EvalDistEq (sampleWorld direction selected other)
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.cells (counts direction selected other)) := by
  cases direction <;>
    simp only [sampleWorld, sampleContext, counts,
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.cells,
      RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.cells,
      RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.initial,
      bind_assoc, pure_bind, worldOf_server, worldOf_beacon]
  case beaconToServer =>
    apply EvalDistEq.bind_right ($ᵗ RootOutput)
    intro root
    exact EvalDistEq.bind_right ($ᵗ RootOutput) fun serverStart =>
      EvalDistEq.bind_bind_swap (sampleCells other) ($ᵗ RootOutput)
        (fun serverCells beaconStart => do
          let beaconCells ← sampleCells selected
          pure (partsWorld root serverStart beaconStart serverCells.1 beaconCells.1))
  case serverToBeacon =>
    apply EvalDistEq.bind_right ($ᵗ RootOutput)
    intro root
    refine (EvalDistEq.bind_right ($ᵗ RootOutput) (fun beaconStart =>
      EvalDistEq.bind_bind_swap (sampleCells other) ($ᵗ RootOutput)
        (fun beaconCells serverStart => do
          let serverCells ← sampleCells selected
          pure (partsWorld root serverStart beaconStart serverCells.1 beaconCells.1)))).trans ?_
    refine (EvalDistEq.bind_bind_swap ($ᵗ RootOutput) ($ᵗ RootOutput)
      (fun beaconStart serverStart => do
        let beaconCells ← sampleCells other
        let serverCells ← sampleCells selected
        pure (partsWorld root serverStart beaconStart serverCells.1 beaconCells.1))).trans ?_
    exact EvalDistEq.bind_right ($ᵗ RootOutput) fun serverStart =>
      EvalDistEq.bind_right ($ᵗ RootOutput) fun beaconStart =>
        EvalDistEq.bind_bind_swap (sampleCells other) (sampleCells selected)
          (fun beaconCells serverCells => pure
            (partsWorld root serverStart beaconStart serverCells.1 beaconCells.1))

/-- The unchanged context sampler charges root32, opposite start32 and every opposite full76 cell. -/
theorem sample_context_queries (other : Nat) :
    (sampleContext other).IsTotalQueryBound (64 + 76 * other) := by
  unfold sampleContext
  have bound := isTotalQueryBound_bind
    (CtxComputationalSecurity.uniformFixedBytes_isTotalQueryBound 32) (fun root =>
      isTotalQueryBound_bind (CtxComputationalSecurity.uniformFixedBytes_isTotalQueryBound 32) (fun start =>
        isTotalQueryBound_bind
          (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.sampleCells_queries other)
          (fun cells => show (pure (root, start, cells.1) : ProbComp Context).IsTotalQueryBound 0 from trivial)))
  convert bound using 1; omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop









/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.counts' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.counts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.sampleContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.sampleContext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.sampleWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.sampleWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.partsWorld' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.partsWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.worldOf_server' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.worldOf_server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.worldOf_beacon' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.worldOf_beacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.sample_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.sample_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.sample_context_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.sample_context_queries
