-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps
/-! Per-step history and counting facts of the root/test-instrumented record handler of the control (S6 of the live forward-secrecy non-vacuity controls). A live read records exactly one observation: the read request with the reply of the actual native field read at the current native state, and changes nothing else that the later steps use. An original public query appends exactly one public ledger transcript entry and leaves the recorded read observations unchanged (its lower callbacks only advance the history clock). Consequently, along a counted read interleaving of any program, the advanced cursor equals the start cursor plus the number of appended transcript entries, and if no read is scheduled at any cursor the interleaving passes, the read observations are unchanged. Statements hold for every HMAC and every shared tag. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary modeEmbed)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
variable {n : Nat} {A B : Type}
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run
  RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup


private abbrev Base (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) (Tagged sharedTag hmac) created owned
private abbrev Request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request
private abbrev Full := RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P
private abbrev RootState (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) (Tagged sharedTag hmac) created owned
private abbrev History := RegistrationNativePlatformPublicAdapterLiveDisclosure.History control Unit
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave (interleaveCount count_query_bind)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps (read_keep reads_keep)
open RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence (emitReads)

/-- Simulation into oracle computations only shrinks the support. -/
theorem simulate_support {J K : Type} {spec : OracleSpec J} {target : OracleSpec K} (impl : QueryImpl spec (OracleComp target))
    (work : OracleComp spec A) : ∀ value ∈ support (simulateQ impl work), value ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure value =>
      intro other supported
      simpa using supported
  | query_bind query next ih =>
      intro value supported
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, mem_support_bind_iff] at supported
      obtain ⟨reply, _, rest⟩ := supported
      simp only [mem_support_bind_iff]
      exact ⟨reply, mem_support_query query reply, ih reply value rest⟩

/-- A stateful simulation keeps every reached value inside the support of the original computation. -/
theorem run_value {J σ : Type} {spec : OracleSpec J} (impl : QueryImpl spec (StateT σ ProbComp)) (work : OracleComp spec A)
    (before : σ) : ∀ result ∈ support ((simulateQ impl work).run before), result.1 ∈ support work := by
  intro result supported
  apply OracleComp.support_simulateQ_run'_subset impl work before
  rw [StateT.run'_eq, support_map]
  exact ⟨result, supported, rfl⟩

private theorem observed_length {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (query : RegistrationNativeInterface.Query) (ledger : Ledger) :
    ∀ value ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLedgerCompile.lower.mapStateTBase
      (RegistrationNativeLedger.handler crypto codec serverKid bounds)) (RegistrationNativeInterface.observeFull query)).run ledger),
      value.2.transcript.length = ledger.transcript.length + 1 := by
  intro value supported
  rcases query with (coin | command) | secrecy
  · simp only [RegistrationNativeInterface.observeFull, simulateQ_spec_query, QueryImpl.mapStateTBase,
      RegistrationNativeLedger.handler, StateT.run_mk] at supported
    have inner := simulate_support _ _ value supported
    simp only [StateT.run, support_map, Set.mem_image] at inner
    obtain ⟨reply, _, rfl⟩ := inner
    simp [RegistrationNativeLedger.record]
  · simp only [RegistrationNativeInterface.observeFull, simulateQ_spec_query, simulateQ_bind, simulateQ_pure,
      QueryImpl.mapStateTBase, RegistrationNativeLedger.handler, StateT.run_bind, StateT.run_mk, StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
    obtain ⟨middle, called, rfl⟩ := supported
    have inner := simulate_support _ _ middle called
    simp only [StateT.run, support_map, Set.mem_image] at inner
    obtain ⟨reply, _, rfl⟩ := inner
    simp [RegistrationNativeLedger.record]
  · simp only [RegistrationNativeInterface.observeFull, simulateQ_spec_query, QueryImpl.mapStateTBase,
      RegistrationNativeLedger.handler, StateT.run_mk] at supported
    have inner := simulate_support _ _ value supported
    simp only [StateT.run, support_map, Set.mem_image] at inner
    obtain ⟨result, _, rfl⟩ := inner
    simp

/-- Every lowered original public query of the ledger compiler appends exactly one public transcript entry. -/
theorem lowered_length {Reader Response : Type} (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (query : Full.Domain) (ledger : Ledger) :
    ∀ value ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds .P
      query).run ledger), value.2.transcript.length = ledger.transcript.length + 1 := by
  intro value supported
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper, QueryImpl.apply_compose,
    RegistrationNativePlatformPublicAdapterInterface.modeAdapter, simulateQ_spec_query] at supported
  exact observed_length crypto codec serverKid bounds _ ledger value supported

/-- One original public query of the instrumented handler appends exactly one public transcript entry and leaves the recorded read observations unchanged. -/
theorem query_step (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : Full.Domain) (before : RootState (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
      created owned (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      serverKid bounds .P (.inl query)).run before),
      result.2.1.transcript.length = before.1.transcript.length + 1 ∧
      (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) created owned result.2.2).observations = (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) created owned before.2).observations := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro result supported
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler, QueryImpl.flattenStateT,
    QueryImpl.mapStateTBase, StateT.run, StateT.mk, support_map, Set.mem_image] at supported
  obtain ⟨⟨⟨reply, ledger⟩, trace⟩, reached, rfl⟩ := supported
  refine ⟨lowered_length _ _ _ _ query before.1 (reply, ledger) (run_value _ _ before.2 _ reached), ?_⟩
  have kept := PqxdhRecordLiftFlat.support_keep_oracle
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep (Tagged sharedTag hmac) created owned
      (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.scope (Tagged sharedTag hmac) created owned query before))
    (fun current => (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) created owned current).observations = (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) created owned before.2).observations)
    (fun lower current held next called => by
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep, StateT.run,
        support_map, Set.mem_image] at called
      obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := called
      exact held)
    _ before.2 rfl _ reached
  exact kept

/-- A live read records exactly its request with the actual native field reply at the current native state, and keeps the ledger, the joint source/root state and the test snapshots. -/
theorem read_step (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (request : Request) (before : RootState (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
      created owned (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      serverKid bounds .P (.inr request)).run before),
      result.2.1 = before.1 ∧ result.2.2.1.1 = before.2.1.1 ∧ result.2.2.2 = before.2.2 ∧
      RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) created owned result.2.2 = RegistrationNativePlatformPublicAdapterLiveDisclosure.note request
        (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created owned request before.2.1.1.1.1.1.1.1)
        (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) created owned before.2) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro result supported
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.read,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.delegate,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.readOperation,
    StateT.run, map_pure, mem_support_pure_iff] at supported
  subst supported
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A list of live reads records its requests in order, each with the actual native field reply at the unchanged native state. -/
theorem reads_step (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (requests : List Request) (before : RootState (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
      created owned (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      serverKid bounds .P) (emitReads (base := Full) requests)).run before),
      result.2.1 = before.1 ∧ result.2.2.1.1 = before.2.1.1 ∧ result.2.2.2 = before.2.2 ∧
      RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) created owned result.2.2 = requests.foldl (fun prior request => RegistrationNativePlatformPublicAdapterLiveDisclosure.note request
        (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created owned request before.2.1.1.1.1.1.1.1) prior)
        (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) created owned before.2) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  induction requests generalizing before with
  | nil =>
    intro result supported
    simp only [emitReads, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst supported
    exact ⟨rfl, rfl, rfl, rfl⟩
  | cons request rest ih =>
    intro result supported
    simp only [emitReads, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, called, following⟩ := supported
    obtain ⟨ledgerSame, baseSame, snapSame, historyStep⟩ :=
      read_step sharedTag hmac created owned serverKid bounds request before middle called
    obtain ⟨ledgerRest, baseRest, snapRest, historyRest⟩ := ih middle.2 result following
    refine ⟨ledgerRest.trans ledgerSame, baseRest.trans baseSame, snapRest.trans snapSame, ?_⟩
    rw [historyRest, historyStep, baseSame, List.foldl_cons]

/-- Counting along a counted read interleaving of any program: the cursor never decreases, it advances by exactly the number of appended public transcript entries, and if no read is scheduled at any cursor it passes, the read observations are unchanged. -/
theorem count_track (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (beforeQuery : Nat → List Request) (work : OracleComp Full A) (cursor : Nat)
    (before : RootState (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
      created owned (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      serverKid bounds .P) (interleaveCount beforeQuery work cursor)).run before),
      cursor ≤ result.1.2 ∧ result.1.2 + before.1.transcript.length = cursor + result.2.1.transcript.length ∧
      ((∀ index, cursor ≤ index → index < result.1.2 → beforeQuery index = []) →
        (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) created owned result.2.2).observations = (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) created owned before.2).observations) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  induction work using OracleComp.inductionOn generalizing cursor before with
  | pure value =>
    intro result supported
    simp only [RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.count_pure, simulateQ_pure,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst supported
    exact ⟨le_refl _, rfl, fun _ => rfl⟩
  | query_bind query next ih =>
    intro result supported
    rw [count_query_bind] at supported
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨afterReads, readsSupport, afterQuery, querySupport, following⟩ := supported
    obtain ⟨readsLedger, _, _, readsHistory⟩ :=
      reads_step sharedTag hmac created owned serverKid bounds (beforeQuery cursor) before afterReads readsSupport
    obtain ⟨queryLength, queryObservations⟩ :=
      query_step sharedTag hmac created owned serverKid bounds query afterReads.2 afterQuery querySupport
    obtain ⟨advanced, counted, quietRest⟩ := ih afterQuery.1 (cursor + 1) afterQuery.2 result following
    rw [readsLedger] at queryLength
    refine ⟨by omega, by omega, fun quiet => ?_⟩
    have empty : beforeQuery cursor = [] := quiet cursor (le_refl _) (by omega)
    rw [empty, List.foldl_nil] at readsHistory
    rw [quietRest (fun index low high => quiet index (by omega) high), queryObservations, readsHistory]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.simulate_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.simulate_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.run_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.run_value

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.lowered_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.lowered_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.query_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.query_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.read_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.read_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.reads_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.reads_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.count_track' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.count_track
