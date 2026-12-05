-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopSampler
/-! The actual zero/one-cell games are the real/random-child endpoints of the accepted core. The discarded uniform parent's retained coordinates add no protocol capability or state. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhOrderedChainHybrids RawCtxSelectedParentEntry
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (sampleCells)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (World impl game)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore (privateActual privateRandom privateDecision)

/-- A fixed analysis address for the discarded uniform parent, not a source-reached request. -/
def parentAddress (_context : Context) : JointKdfAddress :=
  FixedHkdfDomain.ratchet.address (default : RootOutput).toList

/-- The next chain of an explicitly uniform full parent has exactly the original uniform-start law. -/
theorem uniform_start {Value : Type} (next : RootOutput → ProbComp Value) :
    EvalDistEq (do let parent ← $ᵗ FullOutput; next (nextChain parent))
      (($ᵗ RootOutput) >>= next) := by
  exact (fullOutput_observed (fun _ start => next start)).trans
    (EvalDistEq.bind_const ($ᵗ Material) (($ᵗ RootOutput) >>= next))

variable {ι : Type} {Other : OracleSpec ι} {Result : Type}

/-- The actual zero-cell game is exactly the accepted core's real-child game. -/
theorem actual_endpoint (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (other : QueryImpl Other ProbComp) (work : OracleComp
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + Other) Result)
    (stop : Direction → Nat) (hidden : 0 < stop direction) (ok : Result → Bool)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) (opposite : Nat) :
    EvalDistEq (game source (sampleWorld direction 0 opposite) other work stop ok span cands)
      (privateActual source (sampleContext opposite) parentAddress
        (observed source direction other work stop) (restOk source direction ok span cands)
        (hiddenCands direction span cands)) := by
  apply EvalDistEq.symm
  simp only [game, sampleWorld, privateActual, RawCtxSelectedParentCandidates.sample,
    RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.sampleCells, bind_assoc, pure_bind]
  apply EvalDistEq.bind_right (sampleContext opposite)
  intro context
  have same := congrArg (fun follow : FullOutput → ProbComp Bool => ($ᵗ FullOutput) >>= follow)
    (funext (fun parent => (run_empty source direction context (fromOutput (parentAddress context) parent)
      (nextChain parent) other work stop hidden ok span cands).symm))
  rw [same]
  exact uniform_start (fun start =>
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.event source
        (worldOf direction context start []) ok span cands <$>
      simulateQ (impl source (worldOf direction context start []) stop + other) work)

/-- The actual one-cell game is exactly the accepted core's independent-child game. -/
theorem random_endpoint (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (other : QueryImpl Other ProbComp) (work : OracleComp
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + Other) Result)
    (stop : Direction → Nat) (hidden : 0 < stop direction) (ok : Result → Bool)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) (opposite : Nat) :
    EvalDistEq (game source (sampleWorld direction 1 opposite) other work stop ok span cands)
      (privateRandom (sampleContext opposite) parentAddress
        (observed source direction other work stop) (restOk source direction ok span cands)
        (hiddenCands direction span cands)) := by
  apply EvalDistEq.symm
  simp only [game, sampleWorld, privateRandom, RawCtxSelectedParentCandidates.sample,
    RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.sampleCells, bind_assoc, pure_bind]
  apply EvalDistEq.bind_right (sampleContext opposite)
  intro context
  have same := congrArg (fun follow : FullOutput → ProbComp Bool => ($ᵗ FullOutput) >>= follow)
    (funext (fun parent => congrArg (fun follow : FullOutput → ProbComp Bool => ($ᵗ FullOutput) >>= follow)
      (funext (fun child => (run_world source direction context (fromOutput (parentAddress context) parent)
        (nextChain parent) child other work stop hidden ok span cands).symm))))
  rw [same]
  exact uniform_start (fun start => do
    let child ← $ᵗ FullOutput
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.event source
        (worldOf direction context start [child]) ok span cands <$>
      simulateQ (impl source (worldOf direction context start [child]) stop + other) work)

/-- Rerunning any unchanged client/event respects the exact original World-sampler identity. -/
theorem game_context (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (selected opposite : Nat) (other : QueryImpl Other ProbComp) (work : OracleComp
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + Other) Result)
    (stop : Direction → Nat) (ok : Result → Bool) (span : Direction → Result → Nat)
    (cands : Result → List RootOutput) :
    EvalDistEq (game source
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.cells (counts direction selected opposite))
        other work stop ok span cands)
      (game source (sampleWorld direction selected opposite) other work stop ok span cands) :=
  (sample_world direction selected opposite).symm.bind_left (fun world =>
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.event source world ok span cands <$>
      simulateQ (impl source world stop + other) work)

/-- The literal original zero-cell World game is the actual core endpoint. -/
theorem actual_cells (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (other : QueryImpl Other ProbComp) (work : OracleComp
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + Other) Result)
    (stop : Direction → Nat) (hidden : 0 < stop direction) (ok : Result → Bool)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) (opposite : Nat) :
    EvalDistEq (game source
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.cells (counts direction 0 opposite))
        other work stop ok span cands)
      (privateActual source (sampleContext opposite) parentAddress
        (observed source direction other work stop) (restOk source direction ok span cands)
        (hiddenCands direction span cands)) :=
  (game_context source direction 0 opposite other work stop ok span cands).trans
    (actual_endpoint source direction other work stop hidden ok span cands opposite)

/-- The literal original one-cell World game is the independent-child core endpoint. -/
theorem random_cells (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (other : QueryImpl Other ProbComp) (work : OracleComp
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + Other) Result)
    (stop : Direction → Nat) (hidden : 0 < stop direction) (ok : Result → Bool)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) (opposite : Nat) :
    EvalDistEq (game source
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.cells (counts direction 1 opposite))
        other work stop ok span cands)
      (privateRandom (sampleContext opposite) parentAddress
        (observed source direction other work stop) (restOk source direction ok span cands)
        (hiddenCands direction span cands)) :=
  (game_context source direction 1 opposite other work stop ok span cands).trans
    (random_endpoint source direction other work stop hidden ok span cands opposite)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.parentAddress' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.parentAddress

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.uniform_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.uniform_start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.actual_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.actual_endpoint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.random_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.random_endpoint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.game_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.game_context

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.actual_cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.actual_cells

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.random_cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.random_cells
