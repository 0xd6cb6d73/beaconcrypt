-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopEvent
/-! The first-cell observer keeps the root and opposite lineage as its sampled context. Only selected chain zero is replaced; the supplied first cell retains every observable later coordinate. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhOrderedChainHybrids RawCtxSelectedParentEntry
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt cellAt sampleCells)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (World impl)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- Root, opposite start and the opposite eager cell list; the hidden selected start is absent. -/
abbrev Context := RootOutput × RootOutput × List FullOutput

/-- The exact World assembled from a context, selected start and selected eager cells. -/
def worldOf (direction : Direction) (context : Context) (start : RootOutput)
    (cells : List FullOutput) : World :=
  ⟨context.1, fun other => if other = direction then start else context.2.1,
    fun other => if other = direction then cells else context.2.2⟩

/-- The target-free observer uses a placeholder start and the actual supplied child at cell zero. -/
def observedWorld (direction : Direction) (context : Context) (child : FullOutput) : World :=
  worldOf direction context default [child]

/-- Replacing the selected start leaves the same context and eager cells. -/
theorem withStart_worldOf (direction : Direction) (context : Context) (left right : RootOutput)
    (cells : List FullOutput) :
    withStart (worldOf direction context left cells) direction right = worldOf direction context right cells := by
  simp only [withStart, worldOf]
  congr 1
  funext other
  by_cases same : other = direction <;> simp [same]

/-- The child-zero observer implements the exact same service without receiving the hidden start. -/
theorem impl_world (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (context : Context) (start : RootOutput) (child : FullOutput) (stop : Direction → Nat)
    (hidden : 0 < stop direction) :
    impl source (worldOf direction context start [child]) stop =
      impl source (observedWorld direction context child) stop := by
  simpa only [withStart_worldOf, observedWorld] using
    impl_first_start source (worldOf direction context start [child]) direction default child []
      (by simp [worldOf]) stop hidden

/-- The supplied child makes every original gate except hidden zero computable by the observer. -/
theorem event_world {Result : Type} (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (context : Context) (start : RootOutput) (child : FullOutput) (ok : Result → Bool)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) (result : Result) :
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.event source
        (worldOf direction context start [child]) ok span cands result =
      RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.privateDecision
        (restOk source direction ok span cands) (hiddenCands direction span cands)
        start (result, observedWorld direction context child) := by
  have fact := event_first_start source (worldOf direction context start [child]) direction default child []
    (by simp [worldOf]) ok span cands result
  rw [withStart_worldOf] at fact
  simpa only [observedWorld, worldOf, ↓reduceIte] using fact

variable {ι : Type} {Other : OracleSpec ι} {Result : Type}

/-- Rerun the unchanged work at the child-zero World, retaining its complete result and computable World. -/
noncomputable def observed (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (other : QueryImpl Other ProbComp) (work : OracleComp
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + Other) Result)
    (stop : Direction → Nat) (context : Context × Entry) (child : FullOutput) : ProbComp (Result × World) :=
  (fun result => (result, observedWorld direction context.1 child)) <$>
    simulateQ (impl source (observedWorld direction context.1 child) stop + other) work

/-- The exact original run/event with a supplied first cell is the target-free observer decision. -/
theorem run_world (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (context : Context) (entry : Entry) (start : RootOutput) (child : FullOutput)
    (other : QueryImpl Other ProbComp) (work : OracleComp
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + Other) Result)
    (stop : Direction → Nat) (hidden : 0 < stop direction) (ok : Result → Bool)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) :
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.event source
        (worldOf direction context start [child]) ok span cands <$>
      simulateQ (impl source (worldOf direction context start [child]) stop + other) work =
    RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.privateDecision
        (restOk source direction ok span cands) (hiddenCands direction span cands) start <$>
      observed source direction other work stop (context, entry) child := by
  simp only [observed, Functor.map_map]
  rw [← impl_world source direction context start child stop hidden]
  apply congrArg (fun decision => decision <$>
    simulateQ (impl source (worldOf direction context start [child]) stop + other) work)
  funext result
  exact event_world source direction context start child ok span cands result

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop









/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.Context' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.Context

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.worldOf' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.worldOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.observedWorld' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.observedWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.withStart_worldOf' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.withStart_worldOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.impl_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.impl_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.event_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.event_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.run_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.run_world
