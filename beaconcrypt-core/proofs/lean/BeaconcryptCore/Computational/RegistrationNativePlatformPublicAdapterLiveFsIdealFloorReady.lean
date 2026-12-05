-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup

/-! A Ready returned by the actual supported physical startup supplies its own cold native floor internally. Its SAME physical World has empty Server peers; the existing literal cold representation preserves that empty table, and the original empty client supplies the snapshot floor. No arbitrary-Ready emptiness or caller initialization certificate is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH SnapFloor FloorR)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (AdversarySpec recordFlat)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (initializedRuntime)
variable {n : Nat} {I KemSK R Error P A E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

private theorem cold_floor (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (empty : ∀ server, initial.state.server.world.world.1.server = some server →
      ∀ identifier, server.records.server.peers identifier = none) :
    ServerFloorH (cold (KemSK := KemSK) (RegistrationNativeKemServerState.project initial.state, previous)).1.1 := by
  intro identifier current found
  simp only [kernel, cold, knownNative, knownEnvironment, knownRecord,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coldNativeH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coldEnvironmentH,
    RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.mask,
    RegistrationNativeKemServerState.ofNative, RegistrationNativeKemServerState.maskServer,
    RegistrationNativeKemWorldUniform.mask,
    RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.fromWorld,
    RawCtxGenericRoleStorage.mapServer] at found
  cases present : initial.state.server.world.world.1.server with
  | none =>
      simp only [present, Option.map_none, Option.bind_none] at found
      cases found
  | some server =>
      have absent := empty server present identifier
      simp only [present, Option.map_some, Option.bind_some,
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.fromServer,
        RawCtxGenericRoleStorage.fromServer, absent, Option.map_none] at found
      cases found

variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [primitive : AdapterInitEdPrimitive.Operations] [standard : AdapterServerConstructorPrimitive.Standard]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : AdapterPublicWrapperRequestMonad.CryptoOperations (RustT ProbComp)]
variable [originalLocal : AdapterPublicWrapperRequestMonad.LocalOperations (RustT (StateT P ProbComp))]

/-- The SAME actual returned Ready supplies both flattened initial floors from its supported physical startup. -/
theorem ready_floor (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (generator : rand_core.TryCryptoRng R Error) (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (physical : AdapterServerConstructorRunner.Receipt n KemSK R source × PqxdhRecordLiftWorld.State n)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (supported : physical ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw
      setup generator view previous identityIndex identifier rng)) (returned : physical.1.ready = some ready) :
    FloorR (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial previous ready) := by
  constructor
  · apply cold_floor previous ready.initial
    have shape := RegistrationNativePlatformPublicAdapterInitializationPhysical.ready_shape setup generator view
      previous identityIndex identifier rng physical ready supported returned
    intro server present peer
    exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.raw_empty setup generator view previous
      identityIndex identifier rng physical supported server (by simpa only [shape.2.2] using present) peer
  · exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.initial_snap

variable [sealing : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}

/-- Actual supported startup supplies the initial floor internally for the complete adaptive flattened run and every draw. -/
theorem initialized_run (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (generator : rand_core.TryCryptoRng R Error) (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (physical : AdapterServerConstructorRunner.Receipt n KemSK R source × PqxdhRecordLiftWorld.State n)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (supported : physical ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw
      cfg.setup generator view previous identityIndex identifier rng)) (returned : physical.1.ready = some ready)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (AdversarySpec source KemSK) A)
    (result : A × RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState n source P KemSK)
    (reached : result ∈ support ((simulateQ (recordFlat (initializedRuntime cfg ready.initial) rootIndex target
      world stop direction ordinal draw serverKid bounds) work).run
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial previous ready))) : FloorR result.2 := by
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.run_floor (initializedRuntime cfg ready.initial)
    rootIndex target world stop direction ordinal draw serverKid bounds work _
    (ready_floor cfg.setup generator view previous identityIndex identifier rng physical ready supported returned) result reached

/-- The actual per-Ready public result projection retains the proved snapshot floor from supported startup. -/
theorem run_ready_floor (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (generator : rand_core.TryCryptoRng R Error) (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (physical : AdapterServerConstructorRunner.Receipt n KemSK R source × PqxdhRecordLiftWorld.State n)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (supported : physical ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw
      cfg.setup generator view previous identityIndex identifier rng)) (returned : physical.1.ready = some ready)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (AdversarySpec source KemSK) A)
    (result : (A × RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle source KemSK) × Bool)
    (reached : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.runReady cfg rootIndex target
      world stop direction ordinal draw serverKid bounds work previous ready)) : SnapFloor result.1.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.runReady, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact (initialized_run cfg generator view previous identityIndex identifier rng physical ready supported returned
    rootIndex target world stop direction ordinal draw serverKid bounds work actual called).2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady.ready_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady.ready_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady.ready_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.raw_empty]


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady.initialized_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady.initialized_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady.initialized_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.run_floor,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady.ready_floor]


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady.run_ready_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady.run_ready_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady.run_ready_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReady.initialized_run]
