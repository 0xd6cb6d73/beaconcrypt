-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLogErasure

/-! Work-generic live KEM-first transport (forward-secrecy lane), the live analogue of `ArchivalKemExecution.source_compiled`.

The archival KEM-first route proves that the actual current source execution is the unchanged ordinary indexed KEM service running a compiled client. The live forward-secrecy game also lets the adversary read private protocol fields at any time and records every read in a chronological history. The previous modules supply the pieces: `LiveFsKemSource` relates the live native core `coreLive` to the archival KEM service (up to the pool's write-only transcript), and `LiveFsKemNative` relates the maintained live source carrier `LiveDisclosureSourceModel.handler` to `coreLive` with the history moved into the client. This module composes them for every client program, so that both the record lowering and the initial-payload challenge lowering can instantiate it.

- `liveClient` is the client that keeps the read history itself (`LiveFsKemNative.historyWrap`); `compiled` runs any live program through the live compiler `LiveFsKemSource.liveFree` and then asks the service once more for the masked client state; `client` is `compiled` of `liveClient`, and `sourceClient` is `liveClient` with its result in the Rust result shape of the source runtime. The terminal request is the existing `get` query, so it is neither a key creation nor a reveal.
- `compiled_run` is the service law of `compiled`: up to the pool transcript, the service run of the compiled program is the live core run, with the terminal reply equal to the masked final native state.
- `carrier_compiled` transports the maintained carrier run of every live client to the service run of `client`, keeping the client result, the complete read history, the masked final native state and every backend coordinate except the pool transcript; `carrier_value` is the value-and-history form on `LiveFsKemSource.implementation`.
- `liveSourceGame` is the actual current source execution with live reads (`LiveDisclosure.interpreter` over the logged dispatcher), started from a carrier state and an arbitrary private source-operation log, observed through its Rust result and read history. `source_carrier` removes the log (`LiveDisclosureLogErasure.program`) and the physical store (`LiveDisclosureSourceModel.program`) internally; `source_compiled` is the planned statement and `source_terminal` its form with the terminal masked state.

Every statement holds for every client program, every carrier state and every log. There is no premise beyond the configuration and construction data, no whole-execution or secrecy premise, no probability term and no assumption. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History)
open RegistrationNativePlatformPublicAdapterLiveFsKemSource (LiveSpec coreLive normalize liveFree)
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

local notation "ServiceSpec" => RegistrationNativePlatformPublicAdapterArchivalKemSource.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Backend" => RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)
local notation "Native" => RegistrationNativeExperiment.State n KemSK source
local notation "Client" => RegistrationNativeKemServerState.State n source

/-! ### The work-generic live KEM client -/

/-- The live client that records the chronological read history itself, from requests and replies only, starting from `history`. -/
noncomputable def liveClient {Value : Type} (history : History source KemSK) (work : OracleComp (LiveSpec source KemSK) Value) :
    OracleComp (LiveSpec source KemSK) (Value × History source KemSK) :=
  (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsKemNative.historyWrap (source := source) (KemSK := KemSK)) work).run history

/-- The history-keeping client with its result in the Rust result shape of the source runtime. -/
noncomputable def sourceClient {Value : Type} (history : History source KemSK) (work : OracleComp (LiveSpec source KemSK) Value) :
    OracleComp (LiveSpec source KemSK) (RustM Value × History source KemSK) :=
  (fun result => ((.ok result.1 : RustM Value), result.2)) <$> liveClient history work

variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)

variable (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)

/-- Any live program compiled to the ordinary indexed KEM service, followed by one terminal `get` of the masked client state. -/
noncomputable def compiled {Result : Type} (program : OracleComp (LiveSpec source KemSK) Result) :
    OracleComp ServiceSpec (Result × Client) := do
  let result ← simulateQ (liveFree (n := n) (setup := setup) (checks := checks) created credential) program
  let terminal ← RegistrationNativePlatformPublicAdapterLiveFsKemInterface.getClient (n := n) (source := source) (E := E) (KemSK := KemSK)
  pure (result, terminal)

/-- The work-generic live KEM client: the history-keeping client of `work`, compiled, with the terminal masked client state. -/
noncomputable def client {Value : Type} (history : History source KemSK) (work : OracleComp (LiveSpec source KemSK) Value) :
    OracleComp ServiceSpec ((Value × History source KemSK) × Client) :=
  compiled (n := n) (setup := setup) (checks := checks) created credential (liveClient history work)

local notation "SourceState" =>
  RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.State (n := n) configuration created credential
local notation "implementationKem" =>
  RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential
local notation "project" => RegistrationNativePlatformPublicAdapterArchivalKemNative.project

/-! ### Service law of the compiled program -/

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A service bind observed up to the pool transcript: the continuation may start from the normalised intermediate backend. -/
private theorem oblivious_bind {X Y : Type} (first : OracleComp ServiceSpec X) (next : X → OracleComp ServiceSpec Y)
    (before : Backend) :
    Prod.map id normalize <$> (simulateQ implementationKem (first >>= next)).run before =
      (Prod.map id normalize <$> (simulateQ implementationKem first).run before) >>= fun middle =>
        Prod.map id normalize <$> (simulateQ implementationKem (next middle.1)).run middle.2 := by
  rw [simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]
  apply bind_congr
  intro middle
  exact RegistrationNativePlatformPublicAdapterLiveFsKemSource.program_oblivious configuration created credential
    (next middle.1) middle.2

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The terminal request returns the masked client state and changes no backend coordinate. -/
private theorem terminal_run {Result : Type} (result : Result) (state : Native × P) :
    (simulateQ implementationKem
      (RegistrationNativePlatformPublicAdapterLiveFsKemInterface.getClient (n := n) (source := source) (E := E) (KemSK := KemSK) >>=
        fun terminal => pure (result, terminal))).run (project state) =
      pure ((result, RegistrationNativeKemServerState.project state.1), project state) := by
  rw [simulateQ_bind, StateT.run_bind,
    RegistrationNativePlatformPublicAdapterLiveFsKemInterface.get_run created credential configuration state, pure_bind,
    simulateQ_pure, StateT.run_pure]

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Service law of `compiled`, for every live program: up to the pool's write-only transcript, the service run is the live core run, and the terminal reply is the masked final native state. -/
theorem compiled_run {Result : Type} (program : OracleComp (LiveSpec source KemSK) Result) (before : Native × P) :
    Prod.map id normalize <$>
        (simulateQ implementationKem (compiled (setup := setup) (checks := checks) created credential program)).run (project before) =
      (fun result => ((result.1, RegistrationNativeKemServerState.project result.2.1), normalize (project result.2))) <$>
        (simulateQ (coreLive configuration created credential) program).run before := by
  unfold compiled
  rw [oblivious_bind, ← RegistrationNativePlatformPublicAdapterLiveFsKemSource.implementation_program,
    RegistrationNativePlatformPublicAdapterLiveFsKemSource.program, bind_map_left, map_eq_bind_pure_comp]
  apply bind_congr
  intro result
  dsimp only [Prod.map, id_eq, Function.comp]
  rw [← RegistrationNativePlatformPublicAdapterLiveFsKemSource.program_oblivious, terminal_run, map_pure]
  rfl

/-! ### Transport from the maintained live carrier -/

/-- The maintained carrier run of every live client is the service run of the work-generic client, keeping the client result, the complete read history, the masked final native state and every backend coordinate except the pool transcript. -/
theorem carrier_compiled {Value : Type} (work : OracleComp (LiveSpec source KemSK) Value) (before : SourceState) :
    (fun result => (((result.1, result.2.2), RegistrationNativeKemServerState.project result.2.1.1.1.1),
        normalize (project result.2.1.1.1))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.handler configuration created credential) work).run
        before =
      Prod.map id normalize <$>
        (simulateQ implementationKem (client (setup := setup) (checks := checks) created credential before.2 work)).run
          (project before.1.1.1) := by
  have carrier := RegistrationNativePlatformPublicAdapterLiveFsKemNative.source_program configuration created credential work before
  have observed := congrArg (fun computation =>
    (fun result => (((result.1, result.2.2), RegistrationNativeKemServerState.project result.2.1.1),
      normalize (project result.2.1))) <$> computation) carrier
  simp only [Functor.map_map] at observed
  refine observed.trans ?_
  rw [client, compiled_run]
  rfl

/-- Value-and-history form on the live KEM source implementation: the carrier's client result and read history have the distribution of the history-keeping client's result. -/
theorem carrier_value {Value : Type} (work : OracleComp (LiveSpec source KemSK) Value) (before : SourceState) :
    (fun result => (result.1, result.2.2)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.handler configuration created credential) work).run
        before =
      Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsKemSource.implementation configuration created credential)
        (liveClient before.2 work)).run (project before.1.1.1) :=
  (RegistrationNativePlatformPublicAdapterLiveFsKemNative.source_value configuration created credential work before).trans
    (RegistrationNativePlatformPublicAdapterLiveFsKemSource.program_value configuration created credential _ _).symm

/-! ### The actual logged source execution -/

/-- The actual source store at a carrier state, carrying an arbitrary private source-operation log beside the platform and the read history. -/
noncomputable def logged (before : SourceState) (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) :
    RegistrationNativePlatformPublicAdapterStore.Store n KemSK R
      (RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.Platform n KemSK R P source) :=
  let stored := RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.physical configuration created credential before
  { stored with backend := (stored.backend.1, ((stored.backend.2.1, log), stored.backend.2.2)) }

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Erasing the log of the logged store gives the carrier's physical store. -/
theorem logged_erase (before : SourceState) (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureLogErasure.eraseStore (logged configuration created credential before log) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.physical configuration created credential before := rfl

/-- The actual current source execution with live reads, on the logged dispatcher, observed through its Rust result and its chronological read history. -/
noncomputable def liveSourceGame {Value : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.LowSpec (source := source) (KemSK := KemSK)) Value)
    (before : SourceState) (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) :
    ProbComp (RustM Value × History source KemSK) :=
  (fun output => (Prod.fst <$> output.1, output.2.2.2)) <$>
    RegistrationNativePlatformPublicAdapterSourceRuntime.run
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter configuration.view configuration.views
        (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created)) work)
      (logged configuration created credential before log)

/-- The actual logged source execution is the maintained carrier run, with the log and the physical store removed internally. -/
theorem source_carrier {Value : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.LowSpec (source := source) (KemSK := KemSK)) Value)
    (before : SourceState) (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) :
    liveSourceGame configuration created credential work before log =
      (fun result => ((.ok result.1 : RustM Value), result.2.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.handler configuration created credential) work).run
          before := by
  have erased := RegistrationNativePlatformPublicAdapterLiveDisclosureLogErasure.program configuration created work
    (logged configuration created credential before log)
  rw [logged_erase, ← RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.program configuration created credential
    work before] at erased
  have observed := congrArg (fun computation =>
    (fun output => (Prod.fst <$> output.1, output.2.2.2)) <$> computation) erased
  simp only [Functor.map_map] at observed
  exact observed

/-- The planned work-generic transport: the actual logged source execution with live reads is the live KEM source implementation running the history-keeping client. -/
theorem source_compiled {Value : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.LowSpec (source := source) (KemSK := KemSK)) Value)
    (before : SourceState) (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) :
    liveSourceGame configuration created credential work before log =
      Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsKemSource.implementation configuration created credential)
        (sourceClient before.2 work)).run (project before.1.1.1) := by
  rw [source_carrier]
  have observed := congrArg (fun computation =>
    (fun result => ((.ok result.1 : RustM Value), result.2)) <$> computation)
    (carrier_value configuration created credential work before)
  simp only [Functor.map_map] at observed
  refine observed.trans ?_
  rw [sourceClient, simulateQ_map, StateT.run_map, Functor.map_map]

/-- The actual logged source execution as the ordinary indexed KEM service running the work-generic client with its terminal masked state. -/
theorem source_terminal {Value : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.LowSpec (source := source) (KemSK := KemSK)) Value)
    (before : SourceState) (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) :
    liveSourceGame configuration created credential work before log =
      (fun result => ((.ok result.1.1.1 : RustM Value), result.1.1.2)) <$>
        (simulateQ implementationKem (client (setup := setup) (checks := checks) created credential before.2 work)).run
          (project before.1.1.1) := by
  rw [source_carrier]
  have observed := congrArg (fun computation =>
    (fun result => ((.ok result.1.1.1 : RustM Value), result.1.1.2)) <$> computation)
    (carrier_compiled configuration created credential work before)
  simp only [Functor.map_map] at observed
  exact observed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.liveClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.liveClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.sourceClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.sourceClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.compiled_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.compiled_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.carrier_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.carrier_compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.carrier_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.carrier_value

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.logged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.logged_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.logged_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.liveSourceGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.liveSourceGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.source_carrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.source_carrier

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.source_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.source_compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.source_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram.source_terminal
