-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel

/-! Read cases for the native and core layers of the live KEM-first route (forward-secrecy lane).

The live execution of the current source, with adaptive private-field reads and the chronological read history, is maintained by `LiveDisclosureSourceModel.handler`: original low callbacks run the actual SDK public carrier, and a read returns `LiveDisclosureNativeFields.read` of the carrier's native state and appends the reply to the History (`LiveDisclosureSourceModel.program` relates this carrier to the physical source runtime). The previous module (`LiveFsKemSource`) relates the live native core `coreLive` to the archival KEM service. This module closes the gap between the two:

- `coreHistory` is `coreLive` with the read History kept beside the native state, and `sourceProject` keeps, of a carrier state, only the native state, the backend and the History;
- `source_query` is the per-query law from the carrier to `coreHistory`: a low callback by the archive-free half of the archival core law (`ExtractedSdkPublic.query` followed by `AuditLowModel.native_query`), a read by definition; `read_source` additionally identifies the core read reply with the literal field of the physical source objects (`LiveDisclosureSourceModel.read_reply`, i.e. `LiveDisclosureNative.read_source`);
- `program_native` lifts it to every live client: the carrier run, projected, is the `coreHistory` run from the projected state;
- `historyWrap` computes the same History on the client side from requests and replies only, and `history_program` moves the History from the core into the client, so that `source_program` and `source_value` express the carrier run through `coreLive` itself, the object on which `LiveFsKemSource.program` acts.

Every statement holds for every query, every client and every state. There is no premise beyond the configuration and construction data, no probability term and no assumption. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request History tick note)
open RegistrationNativePlatformPublicAdapterLiveFsKemSource (LiveSpec coreLive)
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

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

local notation "Native" => RegistrationNativeExperiment.State n KemSK source
local notation "SourceState" =>
  RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.State (n := n) configuration created credential

/-! ### Carrier layer to the live core with history -/

/-- The live native core with the chronological read history kept beside the native state: low callbacks run the archival `coreModel` and tick the history, reads return the native getter and note the reply. -/
noncomputable def coreHistory : QueryImpl (LiveSpec source KemSK) (StateT ((Native × P) × History source KemSK) ProbComp)
  | .inl query => fun before => (fun result => (result.1, (result.2, tick before.2))) <$>
      (RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential query).run before.1
  | .inr request => fun before =>
      let reply := RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request before.1.1
      pure (reply, (before.1, note request reply before.2))

/-- Keep of a carrier state only the native state, the backend and the read history. -/
def sourceProject (before : SourceState) : (Native × P) × History source KemSK :=
  (before.1.1.1, before.2)

/-- Per-query law from the maintained carrier to the live core with history: low callbacks by the archive-free half of the archival core law, reads by definition. -/
theorem source_query (query : (LiveSpec source KemSK).Domain) (before : SourceState) :
    Prod.map id (sourceProject configuration created credential) <$>
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.handler configuration created credential query).run before =
      (coreHistory configuration created credential query).run (sourceProject configuration created credential before) := by
  cases query with
  | inl query =>
    have publicStep := RegistrationNativePlatformExtractedSdkPublic.query
      (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential)
      (RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) configuration created credential)
      (RegistrationNativePlatformPublicAdapterDispatcher.calls configuration created credential) query before.1
    have native := RegistrationNativePlatformPublicAdapterAuditLowModel.native_query configuration created credential
      query before.1.1
    have step := (congrArg (fun computation => Prod.map id Prod.fst <$> computation) publicStep).trans native
    simp only [Functor.map_map] at step
    have shifted := congrArg (fun computation =>
      (fun result => (result.1, (result.2, tick before.2))) <$> computation) step
    simp only [Functor.map_map] at shifted
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.handler, coreHistory, sourceProject,
      StateT.run, Functor.map_map]
    exact shifted
  | inr request => rfl

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Read case against the physical source: the live core read returns the literal field of the actual currently returned source objects, and only notes it in the history. -/
theorem read_source (request : Request) (before : SourceState) :
    (coreHistory configuration created credential (.inr request)).run (sourceProject configuration created credential before) =
      pure (RegistrationNativePlatformPublicAdapterLiveDisclosure.read configuration.view configuration.views request
          (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
            (RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.physical configuration created credential before)),
        (before.1.1.1, note request
          (RegistrationNativePlatformPublicAdapterLiveDisclosure.read configuration.view configuration.views request
            (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
              (RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.physical configuration created credential before)))
          before.2)) := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.read_reply]
  rfl

/-- Work-generic carrier law: every live client over the low callbacks and reads, run on the maintained carrier and projected, is the live core run with history from the projected state. -/
theorem program_native {Value : Type} (work : OracleComp (LiveSpec source KemSK) Value) (before : SourceState) :
    Prod.map id (sourceProject configuration created credential) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.handler configuration created credential) work).run
          before =
      (simulateQ (coreHistory configuration created credential) work).run (sourceProject configuration created credential before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (sourceProject configuration created credential)
    (source_query configuration created credential) work before

/-! ### The history moves into the client -/

/-- Client-side chronological history: the same `tick`/`note` as the source interpreter, computed from requests and replies only. -/
def historyWrap : QueryImpl (LiveSpec source KemSK) (StateT (History source KemSK) (OracleComp (LiveSpec source KemSK)))
  | .inl query => fun history => (fun reply => (reply, tick history)) <$> (LiveSpec source KemSK).query (.inl query)
  | .inr request => fun history =>
      (fun reply => (reply, note request reply history)) <$> (LiveSpec source KemSK).query (.inr request)

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The live core with history is the history-free live core running the client that keeps the history itself. -/
theorem history_program {Value : Type} (work : OracleComp (LiveSpec source KemSK) Value)
    (state : Native × P) (history : History source KemSK) :
    (simulateQ (coreHistory configuration created credential) work).run (state, history) =
      (fun result => (result.1.1, (result.2, result.1.2))) <$>
        (simulateQ (coreLive configuration created credential)
          ((simulateQ (historyWrap (source := source) (KemSK := KemSK)) work).run history)).run state := by
  induction work using OracleComp.inductionOn generalizing state history with
  | pure value => simp
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    cases query with
    | inl query =>
      simp only [historyWrap, coreHistory, map_bind]
      simp only [StateT.run, simulateQ_map, simulateQ_spec_query, bind_map_left, coreLive]
      rw [map_apply, bind_map_left]
      apply bind_congr
      intro result
      exact ih result.1 result.2 (tick history)
    | inr request =>
      simp only [historyWrap, coreHistory, map_bind]
      simp only [StateT.run, simulateQ_map, simulateQ_spec_query, coreLive, pure_bind]
      exact ih _ state _

/-- Carrier to the live core: the projected carrier run of every live client is the history-free live core running the history-keeping client from the carrier's native state and backend. -/
theorem source_program {Value : Type} (work : OracleComp (LiveSpec source KemSK) Value) (before : SourceState) :
    Prod.map id (sourceProject configuration created credential) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.handler configuration created credential) work).run
          before =
      (fun result => (result.1.1, (result.2, result.1.2))) <$>
        (simulateQ (coreLive configuration created credential)
          ((simulateQ (historyWrap (source := source) (KemSK := KemSK)) work).run before.2)).run before.1.1.1 :=
  (program_native configuration created credential work before).trans
    (history_program configuration created credential work before.1.1.1 before.2)

/-- Value-and-history form: the carrier's client result and complete read history have the distribution of the result of the history-keeping client on the live core. -/
theorem source_value {Value : Type} (work : OracleComp (LiveSpec source KemSK) Value) (before : SourceState) :
    (fun result => (result.1, result.2.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.handler configuration created credential) work).run
          before =
      Prod.fst <$> (simulateQ (coreLive configuration created credential)
          ((simulateQ (historyWrap (source := source) (KemSK := KemSK)) work).run before.2)).run before.1.1.1 := by
  have observed := congrArg (fun computation => (fun result => (result.1, result.2.2)) <$> computation)
    (source_program configuration created credential work before)
  simp only [Functor.map_map] at observed
  exact observed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative.coreHistory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative.coreHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative.sourceProject' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative.sourceProject

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative.source_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative.source_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative.read_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative.read_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative.program_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative.program_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative.historyWrap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative.historyWrap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative.history_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative.history_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative.source_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative.source_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative.source_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemNative.source_value
