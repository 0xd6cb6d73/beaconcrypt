-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored

/-! Each successful constructor Ready supplies its own cold Word state and initialized runtime. The original empty client, zero Known counter, real initial reduction and random-receive states, zero seal counters and false escape flag are assembled explicitly. The result projection keeps the actual full client and escape flag while erasing only the named lower coordinates. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore
  (CoreState AdversarySpec recordFlat innerWith innerFlat first)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx counted_R)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts escape_program)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger (drawConst ledgerGWith)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (initialClientH initializedRuntime)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot (cold)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R A : Type} {base : OracleSpec I}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

abbrev FlatState (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  CoreState n source P KemSK (RandomState × Counts) × Bool

/-- Initialize from this same Ready and previous platform state without replacing its native World. -/
noncomputable def initial (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) :
    FlatState n source P KemSK :=
  ((initialClientH, (cold (RegistrationNativeKemServerState.project ready.initial.state, previous),
    (0, ((AdaptiveCtxDynamicKnownKeys.initialReduction, AdaptiveCtxReceive.initialState), (0, 0))))), false)

/-- Keep the returned value, entire actual client and sticky escape flag. -/
def project (result : A × FlatState n source P KemSK) :
    (A × StateG CellService.Handle source KemSK) × Bool :=
  ((result.1, result.2.1.1), result.2.2)

variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- The complete counted fixed-draw continuation for the same successful Ready. -/
noncomputable def runReady (draw : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (program : OracleComp (AdversarySpec source KemSK) A) (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) :
    ProbComp ((A × StateG CellService.Handle source KemSK) × Bool) :=
  project <$> (simulateQ (recordFlat (initializedRuntime cfg ready.initial) rootIndex target
    world stop direction ordinal draw serverKid bounds) program).run (initial previous ready)

/-- The actual empty client discharges the initial phase condition internally at every supplied Ready. -/
theorem ready_hoist (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (program : OracleComp (AdversarySpec source KemSK) A) (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) :
    runReady cfg rootIndex target world stop direction ordinal PqxdhDeploymentSecrecy.drawBit
      serverKid bounds program previous ready =ᵈ
      (($ᵗ Bool : ProbComp Bool) >>= fun bit => runReady cfg rootIndex target world stop direction ordinal
        (drawConst bit) serverKid bounds program previous ready) := by
  have hoisted := RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_hoist
    (initializedRuntime cfg ready.initial) rootIndex target world stop direction ordinal
    serverKid bounds program (initial previous ready) rfl
  have mapped := hoisted.bind_left (fun result => pure (project result))
  simpa only [runReady, bind_pure_comp, map_bind] using mapped

omit material platform ed primitive in
private theorem map_result {J X Y : Type} {spec : OracleSpec J}
    (f : X → Y) (work : OracleComp spec X) (result : Y)
    (reached : result ∈ support (f <$> work)) :
    ∃ actual ∈ support work, f actual = result := by
  simpa only [support_map, Set.mem_image] using reached

/-- Every fixed-bit Ready continuation derives the initial stored-bit invariant from its actual empty client. -/
theorem ready_stored (bit : Bool) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (program : OracleComp (AdversarySpec source KemSK) A) (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (result : (A × StateG CellService.Handle source KemSK) × Bool)
    (reached : result ∈ support (runReady cfg rootIndex target world stop direction ordinal
      (drawConst bit) serverKid bounds program previous ready)) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.Stored bit result.1.2.ledger.ledger := by
  obtain ⟨actual, called, rfl⟩ := map_result project _ result reached
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.program_stored
    (initializedRuntime cfg ready.initial) rootIndex target world stop direction ordinal
    bit serverKid bounds program (initial previous ready)
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.stored_empty bit) actual called

/-- The original client-result marginal is exactly the same per-Ready counted run after erasing escape and lower states. -/
theorem ready_flat (draw : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (program : OracleComp (AdversarySpec source KemSK) A) (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.R
      RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto
      (ClientRun.ctxRun cfg rootIndex target world stop direction ordinal
        (ledgerGWith draw RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
          cfg.setup.source.crypto serverKid bounds (some target.2.val)) program initialClientH previous ready) =
      Prod.fst <$> runReady cfg rootIndex target world stop direction ordinal draw
        serverKid bounds program previous ready := by
  rw [← counted_R]
  have full := RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.inner_run
    (initializedRuntime cfg ready.initial) rootIndex target world stop direction ordinal
    (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
    draw serverKid bounds program initialClientH
    (cold (RegistrationNativeKemServerState.project ready.initial.state, previous)) 0
    ((AdaptiveCtxDynamicKnownKeys.initialReduction, AdaptiveCtxReceive.initialState), (0, 0))
  have projected := congrArg (fun work : ProbComp
      (((A × (StateG CellService.Handle source KemSK ×
        RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)) × Nat) × (RandomState × Counts)) =>
      (fun result => (result.1.1.1, result.1.1.2.1)) <$> work) full
  have stamped := escape_program
    (innerFlat (initializedRuntime cfg ready.initial) rootIndex target world stop direction ordinal
      draw serverKid bounds) RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape
    program (initial previous ready)
  have erased := congrArg (fun work : ProbComp (A × CoreState n source P KemSK (RandomState × Counts)) =>
    (fun result => (result.1, result.2.1)) <$> work) stamped
  simp only [Functor.map_map, Prod.map, id_eq] at projected erased
  simpa only [ClientRun.ctxRun, ClientRun.ctxRunFull, InitializedWord.clientWork,
    simulateQ_map, StateT.run_map, Functor.map_map, runReady, project, initial,
    initializedRuntime, recordFlat] using projected.trans erased.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.runReady' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.runReady

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.ready_hoist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.ready_hoist

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.ready_stored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.ready_stored

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.ready_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.ready_flat

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.project excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.runReady includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.project, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.recordFlat, simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.ready_hoist includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_hoist]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.ready_stored includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.program_stored, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.stored_empty]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.ready_flat includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.inner_run, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_program, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.counted_R]
