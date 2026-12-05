-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup

/-! The initial ideal as one flattened run. The random CTX endpoint of the initial CTX hop is the initial decision applied to the random replay run of the probed initial CTX challenger (`initial_ideal_run`). Dropping the candidate probes leaves that run's result distribution unchanged, and the probe-free run is exactly the result marginal of a flattened run (`initial_flat`): the literal constructor startup, and on success its own Ready, one preparation and the eager World, followed by the flattened initial handler from its explicit initial state, and a pure projection to the initial result together with the escape receipt. A failed startup gives the same result with a clear receipt for both bits. The initial decision is false whenever the projected client carries the sticky stop flag (`decision_flag_false`). All equalities are exact; no premise appears. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (initializedRuntime)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun (R ideal_run)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx counted_R R_probing)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts escape_program)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup (R_pure R_map R_sample_bind)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore (FlatCore FlatStateI innerI initialFlat escapeI
  upper_run badI)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (StateGI initialG initialClientGI)
open RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute (ctxDecode initialUpper initialCtxRun
  initialCtxDecision initialCtxCands initialOk)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)

/-- The initial CTX result: optional publication, adversary value, final initial client and truncated World. -/
abbrev RI (source : RegistrationNativeMldsa.Source) (KemSK Value : Type) :=
  Option ((RegistrationNativeExperiment.Public × (Value × StateGI CellService.Handle source KemSK)) × CellService.World)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.RI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.RI

/-- The sampled startup world of a successful constructor: its own Ready, one Prepared and the eager World. -/
abbrev ZI (n : Nat) (source : RegistrationNativeMldsa.Source) (KemSK Rng : Type)
    [PublicWrapperPlatform.Material] [PublicWrapperPlatform.Platform] [AdapterInitEdPrimitive.Operations] :=
  AdapterServerConstructorInitialized.Ready n KemSK Rng source ×
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK × CellService.World)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.ZI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.ZI

/-- The explicit initial flattened state of a Ready: empty initial client, its own cold Word, zero Known counter, the initial reduction and receive states, zero seal counters and a clear receipt. -/
def s0I {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Rng : Type}
    [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
    [ed : AdapterInitEdPrimitive.Operations]
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source) : FlatStateI n source P KemSK :=
  ((initialClientGI, (cold (RegistrationNativeKemServerState.project ready.initial.state, previous),
    (0, ((AdaptiveCtxDynamicKnownKeys.initialReduction, AdaptiveCtxReceive.initialState), (0, 0))))), false)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.s0I' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.s0I

/-- The final stop flag of a result; a failed startup has none. -/
def flagOut {source : RegistrationNativeMldsa.Source} {KemSK Value : Type} : RI source KemSK Value → Bool
  | none => false
  | some packet => packet.1.2.2.core.flag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.flagOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.flagOut

/-- The bad predicate on a result with its receipt: the final stop flag or the escape receipt. -/
def badOut {source : RegistrationNativeMldsa.Source} {KemSK Value : Type} (r : RI source KemSK Value × Bool) : Prop :=
  flagOut r.1 = true ∨ r.2 = true

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.badOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.badOut

/-- The pure post-run projection: publication, adversary value, final client and truncated World, with the escape receipt. -/
def postI {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Rng Value : Type}
    [PublicWrapperPlatform.Material] [PublicWrapperPlatform.Platform] [AdapterInitEdPrimitive.Operations]
    (z : ZI n source KemSK Rng) (x : Value × FlatStateI n source P KemSK) : RI source KemSK Value × Bool :=
  (some ((z.1.initial.public, (x.1, x.2.1.1)),
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate .serverToBeacon 0 z.2.2), x.2.2)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.postI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.postI

/-- The projected result is bad exactly when the final flattened state is bad. -/
theorem post_bad {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Rng Value : Type}
    [PublicWrapperPlatform.Material] [PublicWrapperPlatform.Platform] [AdapterInitEdPrimitive.Operations]
    (z : ZI n source KemSK Rng) (x : Value × FlatStateI n source P KemSK) :
    badOut (postI z x) ↔ badI x.2 := Iff.rfl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.post_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.post_bad

section Decision
variable {source : RegistrationNativeMldsa.Source} {KemSK Value : Type} {budget : PqxdhDeploymentInterface.Budget}
variable (fixed : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)
variable (target : Session budget) (bit : Bool) (index : Fin (budget.accept + budget.finish)) (winning : Bool)

/-- A raised final stop flag makes the initial decision false. -/
theorem decision_flag_false (r : RI source KemSK Value) (flagged : flagOut r = true) :
    initialCtxDecision fixed guess target bit index winning r = false := by
  rcases r with _ | ⟨⟨publication, value, client⟩, world⟩
  · simp [flagOut] at flagged
  · simp only [flagOut] at flagged
    simp [initialCtxDecision, RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.decisionOf,
      RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event, initialOk, flagged]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.decision_flag_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.decision_flag_false

/-- A winning result carries a clear final stop flag. -/
theorem decision_flag (r : RI source KemSK Value)
    (decided : initialCtxDecision fixed guess target bit index winning r = true) : flagOut r = false := by
  cases flagged : flagOut r with
  | false => rfl
  | true =>
      rw [decision_flag_false fixed guess target bit index winning r flagged] at decided
      exact absurd decided Bool.false_ne_true

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.decision_flag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.decision_flag

end Decision

section ReadyRun
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Rng A : Type} {base : OracleSpec I}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}

/-- For each Ready, the random replay run of the initial client is the result marginal of the flattened run from `s0I`. -/
theorem ready_flat (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : Session budget) (world : CellService.World) (bit : Bool)
    (program : OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) A)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source) :
    R ctxDecode cfg.setup.source.crypto
      (ClientRun.ctxRun cfg rootIndex target world (stopFrom .serverToBeacon 0) .serverToBeacon 0
        (initialG last (some target.2.val) bit) program initialClientGI previous ready) =
      (fun result => (result.1, result.2.1.1)) <$>
        (simulateQ (initialFlat (initializedRuntime cfg ready.initial) rootIndex target world bit) program).run
          (s0I previous ready) := by
  rw [← counted_R]
  have full := upper_run (initializedRuntime cfg ready.initial) rootIndex target world (stopFrom .serverToBeacon 0)
    .serverToBeacon 0 (initialG last (some target.2.val) bit) (countedCtx ctxDecode cfg.setup.source.crypto) program
    initialClientGI (cold (RegistrationNativeKemServerState.project ready.initial.state, previous)) 0
    ((AdaptiveCtxDynamicKnownKeys.initialReduction, AdaptiveCtxReceive.initialState), (0, 0))
  have projected := congrArg (fun work : ProbComp
      (((A × (StateGI CellService.Handle source KemSK × State n source P KemSK)) × Nat) × (RandomState × Counts)) =>
      (fun result => (result.1.1.1, result.1.1.2.1)) <$> work) full
  have stamped := escape_program (innerI (initializedRuntime cfg ready.initial) rootIndex target world bit) escapeI
    program (s0I previous ready)
  have erased := congrArg (fun work : ProbComp (A × FlatCore n source P KemSK) =>
    (fun result => (result.1, result.2.1)) <$> work) stamped
  simp only [Functor.map_map, Prod.map, id_eq] at projected erased
  simpa only [ClientRun.ctxRun, ClientRun.ctxRunFull, InitializedWord.clientWork,
    simulateQ_map, StateT.run_map, Functor.map_map, s0I, initializedRuntime, initialFlat, innerI,
    RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.upperWith] using projected.trans erased.symm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.ready_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.ready_flat

end ReadyRun

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Rng Error Value : Type}
variable {base : OracleSpec I}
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
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)
variable (identityIndex : Nat) (identifier : U64) (rng : Rng) (previous : P)
variable (target : Session budget) (bit : Bool) (index : Fin (budget.accept + budget.finish)) (winning : Bool)

/-- The initialized source runtime of a sampled startup world. -/
noncomputable def zCfg (z : ZI n source KemSK Rng) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base :=
  initializedRuntime
    (RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
      configuration z.1.initial.created z.1.initial.credential target z.2.1) z.1.initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.zCfg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.zCfg

/-- The flattened initial handler at a sampled startup world, at the selected root index and bit. -/
noncomputable def initialFlatAt (z : ZI n source KemSK Rng) :
    QueryImpl (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK))
      (StateT (FlatStateI n source P KemSK) ProbComp) :=
  initialFlat (zCfg configuration target z) index.val target z.2.2 bit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.initialFlatAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.initialFlatAt

/-- The flattened run at a sampled startup world, from its explicit initial state, followed by the pure projection. -/
noncomputable def runZ (z : ZI n source KemSK Rng) : ProbComp (RI source KemSK Value × Bool) :=
  postI z <$> (simulateQ (initialFlatAt configuration target bit index z)
    (adversary z.1.initial.public)).run (s0I previous z.1)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.runZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.runZ

/-- The initial ideal run with its escape receipt: literal startup; on success one preparation, the eager World and the flattened run; a failed startup returns no result and a clear receipt for both bits. -/
noncomputable def initialIdealRun : ProbComp (RI source KemSK Value × Bool) := do
  let actual ← Startup.packet (n := n) configuration identityIndex identifier rng previous
  match actual.val.1.ready with
  | none => pure (none, false)
  | some ready => do
      let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2
      let world ← RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.slotWorld .serverToBeacon 0
      runZ configuration adversary previous target bit index (ready, prepared, world)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.initialIdealRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.initialIdealRun

/-- The random replay run of the probed initial CTX challenger (the spec's original form of the ideal run). -/
noncomputable def initialIdealLazy : ProbComp (RI source KemSK Value) :=
  R ctxDecode setup.source.crypto
    (RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing
      (initialCtxRun (n := n) configuration adversary identityIndex identifier rng previous target bit index)
      (initialCtxCands target index))

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.initialIdealLazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.initialIdealLazy

/-- The random CTX endpoint of the initial hop is the initial decision applied to the random replay run. -/
theorem initial_ideal_run :
    RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initialIdeal (n := n) configuration adversary guess
        identityIndex identifier rng previous target bit index winning =
      initialCtxDecision setup.source guess target bit index winning <$>
        initialIdealLazy (n := n) configuration adversary identityIndex identifier rng previous target bit index := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initialIdeal
    RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialCtxClient
    RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probingClient initialIdealLazy
  exact ideal_run _ _ _ _

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.initial_ideal_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.initial_ideal_run

omit [AdapterServerConstructorPrimitive.Standard] in
/-- For each supplied Ready, Prepared and World, the random run of the CTX continuation is the result marginal of `runZ`. -/
theorem slot_flat (world : CellService.World) (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    R ctxDecode setup.source.crypto
      (RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.slotReadyRun (n := n) configuration target index.val previous
        (initialUpper target bit) adversary (fun _ => initialClientGI) .serverToBeacon 0 world ready prepared) =
      Prod.fst <$> runZ configuration adversary previous target bit index (ready, prepared, world) := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.slotReadyRun
  rw [R_map]
  have localRun := ready_flat
    (RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
      configuration ready.initial.created ready.initial.credential target prepared)
    index.val target world bit (adversary ready.initial.public) previous ready
  simpa only [runZ, postI, initialFlatAt, zCfg, Functor.map_map,
    RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime, initialUpper] using congrArg
    (fun work => (fun result => some ((ready.initial.public, result),
      RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate .serverToBeacon 0 world)) <$> work) localRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.slot_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.slot_flat

/-- The random run of the probe-free initial CTX challenger is exactly the result marginal of the flattened ideal run. -/
theorem run_flat :
    R ctxDecode setup.source.crypto
      (initialCtxRun (n := n) configuration adversary identityIndex identifier rng previous target bit index) =
      Prod.fst <$> initialIdealRun (n := n) configuration adversary identityIndex identifier rng previous target bit index := by
  unfold initialCtxRun RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxRunOf initialIdealRun
  rw [R_sample_bind, map_bind]
  apply bind_congr
  intro actual
  cases phase : actual.val.1.ready with
  | none => simp only [R_pure, map_pure]
  | some ready =>
      rw [R_sample_bind, map_bind]
      apply bind_congr
      intro prepared
      rw [R_sample_bind, map_bind]
      apply bind_congr
      intro world
      exact slot_flat configuration adversary previous target bit index world ready prepared

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.run_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.run_flat

/-- The probed initial ideal run equals in distribution the result marginal of the flattened ideal run. -/
theorem initial_flat :
    initialIdealLazy (n := n) configuration adversary identityIndex identifier rng previous target bit index =ᵈ
      Prod.fst <$> initialIdealRun (n := n) configuration adversary identityIndex identifier rng previous target bit index := by
  unfold initialIdealLazy
  rw [← run_flat (n := n) configuration adversary identityIndex identifier rng previous target bit index]
  exact R_probing ctxDecode setup.source.crypto _ _

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.initial_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.initial_flat

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat
