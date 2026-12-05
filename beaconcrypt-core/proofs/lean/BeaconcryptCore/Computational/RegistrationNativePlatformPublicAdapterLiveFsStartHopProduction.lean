-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopWorld
/-! Retaining the actual production first cell changes neither source chains nor the original full event. This exact insertion connects the zero-cell endpoint to the first-cell observer. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhOrderedChainHybrids RawCtxSelectedParentEntry
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt cellAt lineageImpl)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (World impl)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- Appending the actual production cell to the empty prefix leaves every chain unchanged. -/
theorem chain_production_first (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) (index : Nat) :
    chainAt source start [] index =
      chainAt source start [RawCtxFullPreimageTester.production source start] index := by
  have same := congrFun (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.impl_extend source start [] 0)
    (.reveal index)
  change (pure (.value (chainAt source start [] index)) :
    ProbComp RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.Reply) =
      pure (.value (chainAt source start [RawCtxFullPreimageTester.production source start] index)) at same
  exact RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.Reply.value.inj
    ((OracleComp.pure_inj _ _).mp same)

/-- Replacing only selected eager cells preserves the original root and both starts. -/
theorem withCells_worldOf (direction : Direction) (context : Context) (start : RootOutput)
    (left right : List FullOutput) :
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.withCells
        (worldOf direction context start left) direction right = worldOf direction context start right := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.withCells, worldOf]
  congr 1
  funext other
  by_cases same : other = direction <;> simp [same]

/-- The original empty-prefix service is unchanged by retaining its actual production cell zero. -/
theorem impl_empty (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (context : Context) (start : RootOutput) (stop : Direction → Nat) :
    impl source (worldOf direction context start []) stop =
      impl source (worldOf direction context start [RawCtxFullPreimageTester.production source start]) stop := by
  have fact := RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl_extend source
    (worldOf direction context start []) direction stop
  rw [withCells_worldOf] at fact
  simpa only [worldOf, ↓reduceIte, List.nil_append, List.length_nil, chainAt] using fact

/-- Production insertion preserves every chain of both directions in the same World. -/
theorem chain_world_empty (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (context : Context) (start : RootOutput) (other : Direction) (index : Nat) :
    chainAt source ((worldOf direction context start []).start other)
        ((worldOf direction context start []).cells other) index =
      chainAt source ((worldOf direction context start [RawCtxFullPreimageTester.production source start]).start other)
        ((worldOf direction context start [RawCtxFullPreimageTester.production source start]).cells other) index := by
  by_cases same : other = direction
  · subst other
    simpa only [worldOf, ↓reduceIte] using chain_production_first source start index
  · simp only [worldOf, same, ↓reduceIte]

/-- Every original event gate remains identical after exact production-cell insertion. -/
theorem event_empty {Result : Type} (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (context : Context) (start : RootOutput) (ok : Result → Bool)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) (result : Result) :
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.event source
        (worldOf direction context start []) ok span cands result =
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.event source
        (worldOf direction context start [RawCtxFullPreimageTester.production source start]) ok span cands result := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.event,
    RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event,
    chain_world_empty source direction context start]
  rfl

/-- The actual zero-cell endpoint is the generic real-child observer, before parent sampling. -/
theorem run_empty {ι : Type} {Other : OracleSpec ι} {Result : Type}
    (source : FixedHkdfSha512NoSaltSource) (direction : Direction) (context : Context) (entry : Entry)
    (start : RootOutput) (other : QueryImpl Other ProbComp) (work : OracleComp
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + Other) Result)
    (stop : Direction → Nat) (hidden : 0 < stop direction) (ok : Result → Bool)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) :
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.event source
        (worldOf direction context start []) ok span cands <$>
      simulateQ (impl source (worldOf direction context start []) stop + other) work =
    RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.privateDecision
        (restOk source direction ok span cands) (hiddenCands direction span cands) start <$>
      observed source direction other work stop (context, entry)
        (RawCtxFullPreimageTester.production source start) := by
  have sameEvent : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.event source
      (worldOf direction context start []) ok span cands =
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.event source
        (worldOf direction context start [RawCtxFullPreimageTester.production source start]) ok span cands :=
    funext (event_empty source direction context start ok span cands)
  rw [sameEvent, impl_empty source direction context start stop]
  exact run_world source direction context entry start (RawCtxFullPreimageTester.production source start)
    other work stop hidden ok span cands

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop







/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.chain_production_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.chain_production_first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.withCells_worldOf' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.withCells_worldOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.impl_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.impl_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.chain_world_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.chain_world_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.event_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.event_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.run_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.run_empty
