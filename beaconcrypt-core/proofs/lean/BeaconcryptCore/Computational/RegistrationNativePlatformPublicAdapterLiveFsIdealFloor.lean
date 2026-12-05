-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady

/-! The original record ideal has no eligible Server-to-Beacon cell zero. Actual supported startup supplies the initial peer/snapshot floor internally, every original flattened query and adaptive run preserves it, and the original result-only probing equivalence retains the final client snapshots without a new caller execution certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor
open AdapterPublicWrapperRustT (RustT)
open AdapterPublicWrapperRequestMonad
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (initializedRuntime)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- The actual native Server peer counter floor. -/
abbrev ServerFloorH {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Native n source P) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.ServerFloorH before

/-- The floor of every stored Server-to-Beacon snapshot. -/
abbrev SnapFloor {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    (before : StateG CellService.Handle source KemSK) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.SnapFloor before

/-- Both operational floors on the actual flattened state. -/
abbrev FloorR {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK T : Type}
    (before : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.CoreState n source P KemSK T × Bool) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.FloorR before

/-- Every actual flattened query preserves both floors for every draw. -/
theorem floor_step {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
    [sealing : AdapterSealPrimitive.Operations] {budget : PqxdhDeploymentInterface.Budget}
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState n source P KemSK) (held : FloorR before)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Range query ×
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState n source P KemSK)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.recordFlat cfg rootIndex target
      world stop direction ordinal draw serverKid bounds query).run before)) : FloorR result.2 :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.floor_step cfg rootIndex target world stop direction ordinal
    draw serverKid bounds query before held result reached

private def ResultFloor {source : RegistrationNativeMldsa.Source} {KemSK A : Type}
    (result : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.RecordResult source KemSK A) : Prop :=
  match result with
  | none => True
  | some packet => SnapFloor packet.1.2.2

private theorem decision_false {source : RegistrationNativeMldsa.Source} {KemSK A : Type}
    (fixed : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (index : Fin (budget.accept + budget.finish))
    (winning : Bool) (result : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.RecordResult source KemSK A)
    (held : ResultFloor result) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision fixed budget filter guess target index
      .serverToBeacon 0 winning result = false := by
  cases result with
  | none => rfl
  | some packet =>
      rcases packet with ⟨⟨publication, actual⟩, world⟩
      have absent := RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.position_ne_zero fixed.crypto budget actual held
      simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision,
        RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.decisionOf, CellService.event,
        RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event, absent, decide_false,
        Bool.and_false, Bool.false_and]

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Rng Error A : Type} {base : OracleSpec I}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := Rng) (Error := Error) (source := source) setup checks)
variable [AdapterServerConstructorPrimitive.Standard]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (identityIndex : Nat) (identifier : U64) (rng : Rng) (previous : P)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK) A)
variable (index : Fin (budget.accept + budget.finish)) (direction : Direction) (depth : Nat)

/-- The original startup packet carries support internally; its SAME returned Ready supplies the literal cold initial floor. -/
theorem floor_init
    (actual : { physical : AdapterServerConstructorRunner.Receipt n KemSK Rng source × PqxdhRecordLiftWorld.State n //
      physical ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw setup configuration.generator
        configuration.view previous identityIndex identifier rng) })
    (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source) (returned : actual.val.1.ready = some ready) :
    FloorR (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial previous ready) := by
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady.ready_floor setup configuration.generator configuration.view
    previous identityIndex identifier rng actual.val ready actual.property returned

/-- The complete original initialized flattened run derives its entering floor from actual startup for every draw. -/
theorem floor_run
    (actual : { physical : AdapterServerConstructorRunner.Receipt n KemSK Rng source × PqxdhRecordLiftWorld.State n //
      physical ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw setup configuration.generator
        configuration.view previous identityIndex identifier rng) })
    (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source) (returned : actual.val.1.ready = some ready)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) (world : CellService.World)
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK) A)
    (result : A × RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState n source P KemSK)
    (reached : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.recordFlat
      (initializedRuntime (RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n) configuration
        ready.initial.created ready.initial.credential target prepared) ready.initial) index.val target world
      (stopFrom direction depth) direction depth draw ready.initial.public.serverKeyId bounds) work).run
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial previous ready))) : FloorR result.2 := by
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady.initialized_run
    (RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n) configuration
      ready.initial.created ready.initial.credential target prepared)
    configuration.generator configuration.view previous identityIndex identifier rng actual.val ready actual.property returned
    index.val target world (stopFrom direction depth) direction depth draw ready.initial.public.serverKeyId bounds work result reached

private theorem runWith_floor (draw : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (result : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.RecordResult source KemSK A × Bool)
    (reached : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.runWith (n := n)
      configuration target identityIndex identifier rng previous bounds adversary index direction depth draw)) :
    ResultFloor result.1 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.runWith, mem_support_bind_iff] at reached
  obtain ⟨actual, _, continued⟩ := reached
  cases returned : actual.val.1.ready with
  | none =>
      simp only [returned, support_pure, Set.mem_singleton_iff] at continued
      subst result
      trivial
  | some ready =>
      simp only [returned, mem_support_bind_iff] at continued
      obtain ⟨prepared, _, world, _, completed⟩ := continued
      simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slotRun, support_map] at completed
      obtain ⟨actualRun, called, rfl⟩ := completed
      exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady.run_ready_floor
        (RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n) configuration
          ready.initial.created ready.initial.credential target prepared)
        configuration.generator configuration.view previous identityIndex identifier rng actual.val ready actual.property returned
        index.val target world (stopFrom direction depth) direction depth draw ready.initial.public.serverKeyId bounds
        (adversary ready.initial.public) actualRun called

/-- Every actual result of the original probing ideal rejects the Build first-record cell, for either winning bit. -/
theorem first_cell_ineligible (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool) (winning : Bool)
    (result : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.RecordResult source KemSK A)
    (reached : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealLazy (n := n)
      configuration target identityIndex identifier rng previous bounds adversary index .serverToBeacon 0)) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision setup.source budget filter guess target index
      .serverToBeacon 0 winning result = false := by
  have equal := RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.record_flat (n := n)
    configuration target identityIndex identifier rng previous bounds adversary index .serverToBeacon 0
  rw [OracleComp.support_eq_of_evalDistEq equal] at reached
  simp only [support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact decision_false setup.source budget filter guess target index winning actual.1
    (runWith_floor configuration target identityIndex identifier rng previous bounds adversary index .serverToBeacon 0
      PqxdhDeploymentSecrecy.drawBit actual called)

/-- The original first-cell challenge event has exactly zero probability for either winning bit. -/
theorem first_cell_lazy_zero (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool) (winning : Bool) :
    Pr{let hit ← (RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision setup.source budget filter guess target index
      .serverToBeacon 0 winning <$> RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealLazy (n := n)
        configuration target identityIndex identifier rng previous bounds adversary index .serverToBeacon 0)}[hit = true] = 0 := by
  apply prEvent_eq_zero_of_forall_mem_support
  intro hit reached
  simp only [support_map] at reached
  obtain ⟨result, called, rfl⟩ := reached
  rw [first_cell_ineligible configuration target identityIndex identifier rng previous bounds adversary index filter guess winning
    result called]
  decide

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.ServerFloorH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.ServerFloorH

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.ServerFloorH excludes [simulateQ]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.SnapFloor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.SnapFloor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.SnapFloor excludes [simulateQ]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.FloorR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.FloorR

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.FloorR excludes [simulateQ]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.floor_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.floor_step

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.floor_step includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.floor_step]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.floor_init' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.floor_init

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.floor_init includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady.ready_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.floor_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.floor_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.floor_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady.initialized_run]


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.first_cell_ineligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.first_cell_ineligible

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.first_cell_ineligible includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.record_flat,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady.run_ready_floor]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.first_cell_lazy_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.first_cell_lazy_zero

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.first_cell_lazy_zero includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.first_cell_ineligible]
