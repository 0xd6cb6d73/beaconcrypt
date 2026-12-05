-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingTrace
import BeaconcryptCore.Computational.RegistrationNativeParsedTargetCaps
/-! The ledger-test guard and the accept coordinate of the concrete live forward-secrecy witness (`LiveFsWitness.witness`) never exclude a run the adversary is allowed to make. Both facts are stated on the root/test-instrumented ordinary record model (`LiveDisclosureRootRecordModel`), started from the literal cold constructor, under exactly the initialization premises of `LiveFsCeilingTrace.depth_lt`.

`test_guard`: when the original secrecy ledger admitted exactly one test, every test snapshot was taken on the handle of that test, so the guard `ledger.test.map TestState.first = some snapshot.scope.handle` holds for every snapshot, in particular for the head snapshot used by the witness. The proof carries an invariant over every public query and live read: an admitted test has count at least one, and every snapshot was taken while a test was admitted and, as long as the count is one, on the first test's handle. A snapshot is only recorded for a lower send reached inside a public test query, and it carries that query's handle; a refused test (inadmissible lengths, or a later handle outside the test session) runs no lower callback at all, so it records nothing and keeps the test state; the first admitted test sets count one with its own handle; every later admitted test raises the count above one; core queries, fresh queries and live reads keep the test state and add no snapshot.

`accept_count` and `accept_lt`: under `LiveRespects`, the final ledger transcript has at most `budget.accept` accept entries, because each public query appends exactly one transcript entry of its own class through the literal mode wrapper and ledger, live reads append none, and the accept-class public queries are at most `budget.accept`. Since the witness's first coordinate is a parsed accept ordinal of that transcript (`TargetCoordinates.parsedOrdinal_lt_acceptCount`), every snapshot linkage has accept coordinate below `budget.accept`, so the `acceptFits` guard never fails on a supported run. These are operational facts of the actual source execution, not cryptographic bounds. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyLedger
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhDeploymentInterface (Budget)
local notation "codecTerm" => RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

private theorem simulate_support {SourceTarget TargetIndex Result : Type}
    {spec : OracleSpec SourceTarget} {target : OracleSpec TargetIndex}
    (implementation : QueryImpl spec (OracleComp target)) (work : OracleComp spec Result) (result : Result)
    (supported : result ∈ support (simulateQ implementation work)) : result ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure value =>
      simp only [simulateQ_pure, mem_support_pure_iff] at supported
      simp only [mem_support_pure_iff, supported]
  | query_bind query next ih =>
      rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at supported
      obtain ⟨reply, reached, tail⟩ := supported
      rw [mem_support_bind_iff]
      exact ⟨reply, mem_support_query query reply, ih reply tail⟩

private theorem preserved {ι κ σ α : Type} {spec : OracleSpec ι} {target : OracleSpec κ}
    (impl : QueryImpl spec (StateT σ (OracleComp target))) (Inv : σ → Prop)
    (step : ∀ query s, Inv s → ∀ result ∈ support ((impl query).run s), Inv result.2)
    (work : OracleComp spec α) (s : σ) (prior : Inv s) :
    ∀ result ∈ support ((simulateQ impl work).run s), Inv result.2 := by
  induction work using OracleComp.inductionOn generalizing s with
  | pure value =>
    intro result reached
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
    subst reached
    exact prior
  | query_bind query next ih =>
    intro result reached
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind] at reached
    obtain ⟨middle, called, reached⟩ := (MonadAttach.mem_support_bind).mp reached
    exact ih middle.1 middle.2 (step query s prior middle called) result reached

section ledger
variable {Reader Response : Type} (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
  (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)

private theorem original_reduce (mode : PqxdhDeploymentInterface.Mode)
    (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) (ledger : RegistrationNativeLedger.State)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode).Range query × RegistrationNativeLedger.State)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds
      mode query).run ledger)) :
    ∃ inner ∈ support ((RegistrationNativeLedger.handler crypto codec serverKid bounds
      (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query)).run ledger), inner.2 = result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler, QueryImpl.apply_compose] at reached
  rw [← QueryImpl.simulateQ_mapStateTBase_run] at reached
  have inner := simulate_support RegistrationNativePlatformPublicAdapterLedgerCompile.lower _ result reached
  cases mode with
  | O =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper,
      RegistrationNativePlatformPublicAdapterInterface.modeAdapter, simulateQ_spec_query] at inner
    exact ⟨result, inner, rfl⟩
  | P =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper, QueryImpl.apply_compose,
      RegistrationNativePlatformPublicAdapterInterface.modeAdapter, simulateQ_spec_query] at inner
    rcases query with (coin | command) | secrecy
    · simp only [RegistrationNativePlatformPublicAdapterInterface.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
        RegistrationNativeInterface.observeFull, simulateQ_spec_query] at inner
      exact ⟨result, inner, rfl⟩
    · simp only [RegistrationNativePlatformPublicAdapterInterface.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
        RegistrationNativeInterface.observeFull, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind,
        StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at inner
      obtain ⟨middle, called, rfl⟩ := inner
      exact ⟨middle, called, rfl⟩
    · simp only [RegistrationNativePlatformPublicAdapterInterface.nativeQuery,
        RegistrationNativeInterface.observeFull, simulateQ_spec_query] at inner
      exact ⟨result, inner, rfl⟩

private theorem original_pure (mode : PqxdhDeploymentInterface.Mode)
    (secrecy : RegistrationNativePlatformPublicAdapterInterface.Secrecy) (ledger : RegistrationNativeLedger.State)
    (value : RegistrationNativeInterface.FullSpec.Range (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy secrecy)) ×
      RegistrationNativeLedger.State)
    (equal : (RegistrationNativeLedger.handler crypto codec serverKid bounds
      (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy secrecy))).run ledger = pure value) :
    ∃ final, (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds
      mode (.inr secrecy)).run ledger = pure final ∧ final.2 = value.2 := by
  cases mode with
  | O =>
    refine ⟨value, ?_, rfl⟩
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler, QueryImpl.apply_compose,
      RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper, RegistrationNativePlatformPublicAdapterInterface.modeAdapter,
      RegistrationNativePlatformPublicAdapterInterface.nativeQuery, simulateQ_spec_query, QueryImpl.mapStateTBase, StateT.run, StateT.mk]
    simp only [StateT.run] at equal
    rw [equal, simulateQ_pure]
  | P =>
    refine ⟨value, ?_, rfl⟩
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler, QueryImpl.apply_compose,
      RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper, RegistrationNativePlatformPublicAdapterInterface.modeAdapter,
      RegistrationNativePlatformPublicAdapterInterface.nativeQuery, RegistrationNativeInterface.observeFull, simulateQ_spec_query,
      QueryImpl.mapStateTBase, StateT.run, StateT.mk]
    simp only [StateT.run] at equal
    rw [equal, simulateQ_pure]

private theorem ledger_rejected (handle : PqxdhDeploymentInterface.Handle) (left right : Pqxdh.Bytes)
    (ledger : RegistrationNativeLedger.State)
    (rejected : ¬ PqxdhDeploymentSecrecy.Admissible left right ∨ ∃ session, ledger.ledger.test = some session ∧
      ¬ PqxdhDeploymentSecrecy.SameSession crypto codec serverKid ledger.ledger.transcript session.first handle) :
    ∃ value, (RegistrationNativeLedger.handler crypto codec serverKid bounds (.inr (.test handle left right))).run ledger = pure value ∧
      value.2.ledger.test = ledger.ledger.test := by
  rw [RegistrationNativeLedger.query_secrecy]
  by_cases admitted : PqxdhDeploymentSecrecy.Admissible left right
  · obtain ⟨session, chosen, other⟩ := rejected.resolve_left (not_not.mpr admitted)
    simp only [PqxdhDeploymentSecrecy.ledgerImpl, StateT.run, admitted, chosen, other, ↓reduceIte, simulateQ_pure, map_pure]
    exact ⟨_, rfl, chosen⟩
  · simp only [PqxdhDeploymentSecrecy.ledgerImpl, StateT.run, admitted, ↓reduceIte, simulateQ_pure, map_pure]
    exact ⟨_, rfl, rfl⟩

private theorem ledger_first (handle : PqxdhDeploymentInterface.Handle) (left right : Pqxdh.Bytes)
    (ledger : RegistrationNativeLedger.State) (admitted : PqxdhDeploymentSecrecy.Admissible left right)
    (empty : ledger.ledger.test = none) (result : Option RawCtxSourceSend.Encrypted × RegistrationNativeLedger.State)
    (reached : result ∈ support ((RegistrationNativeLedger.handler crypto codec serverKid bounds (.inr (.test handle left right))).run ledger)) :
    ∃ bit, result.2.ledger.test = some ⟨bit, handle, 1⟩ := by
  rw [RegistrationNativeLedger.query_secrecy, support_map] at reached
  obtain ⟨inner, called, rfl⟩ := reached
  have original := simulate_support RegistrationNativeLedger.legacyLift _ inner called
  simp only [PqxdhDeploymentSecrecy.ledgerImpl, StateT.run, admitted, empty, ↓reduceIte, mem_support_bind_iff, mem_support_pure_iff] at original
  obtain ⟨bit, _, reply, _, equal⟩ := original
  cases equal
  exact ⟨bit, rfl⟩

private theorem ledger_again (handle : PqxdhDeploymentInterface.Handle) (left right : Pqxdh.Bytes)
    (ledger : RegistrationNativeLedger.State) (admitted : PqxdhDeploymentSecrecy.Admissible left right)
    (session : PqxdhDeploymentSecrecy.TestState) (chosen : ledger.ledger.test = some session)
    (same : PqxdhDeploymentSecrecy.SameSession crypto codec serverKid ledger.ledger.transcript session.first handle)
    (result : Option RawCtxSourceSend.Encrypted × RegistrationNativeLedger.State)
    (reached : result ∈ support ((RegistrationNativeLedger.handler crypto codec serverKid bounds (.inr (.test handle left right))).run ledger)) :
    result.2.ledger.test = some { session with count := session.count + 1 } := by
  rw [RegistrationNativeLedger.query_secrecy, support_map] at reached
  obtain ⟨inner, called, rfl⟩ := reached
  have original := simulate_support RegistrationNativeLedger.legacyLift _ inner called
  simp only [PqxdhDeploymentSecrecy.ledgerImpl, StateT.run, admitted, chosen, same, ↓reduceIte, mem_support_bind_iff,
    mem_support_pure_iff] at original
  obtain ⟨reply, _, equal⟩ := original
  cases equal
  rfl

private theorem ledger_core (query : RegistrationNativeInterface.Spec.Domain) (ledger : RegistrationNativeLedger.State)
    (result : RegistrationNativeInterface.FullSpec.Range (.inl query) × RegistrationNativeLedger.State)
    (reached : result ∈ support ((RegistrationNativeLedger.handler crypto codec serverKid bounds (.inl query)).run ledger)) :
    result.2.ledger.test = ledger.ledger.test := by
  rw [RegistrationNativeLedger.query_forward, support_map] at reached
  obtain ⟨reply, _, rfl⟩ := reached
  rfl

private theorem ledger_fresh (handle : PqxdhDeploymentInterface.Handle) (length : Nat) (ledger : RegistrationNativeLedger.State)
    (result : Option RawCtxSourceSend.Encrypted × RegistrationNativeLedger.State)
    (reached : result ∈ support ((RegistrationNativeLedger.handler crypto codec serverKid bounds (.inr (.fresh handle length))).run ledger)) :
    result.2.ledger.test = ledger.ledger.test := by
  rw [RegistrationNativeLedger.query_secrecy, support_map] at reached
  obtain ⟨inner, called, rfl⟩ := reached
  have original := simulate_support RegistrationNativeLedger.legacyLift _ inner called
  simp only [PqxdhDeploymentSecrecy.ledgerImpl, StateT.run] at original
  split at original
  · simp only [mem_support_bind_iff, mem_support_pure_iff] at original
    obtain ⟨message, _, reply, _, equal⟩ := original
    cases equal
    rfl
  · simp only [mem_support_pure_iff] at original
    cases original
    rfl

private theorem upper_accept (mode : PqxdhDeploymentInterface.Mode)
    (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper mode query).IsQueryBoundP
      (fun full => RegistrationNativeInterface.queryClass full = 3)
      (if RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) = 3 then 1 else 0) := by
  have single : ∀ bound, (RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) = 3 → 0 < bound) →
      OracleComp.IsQueryBoundP ((RegistrationNativeInterface.ModeSpec mode).query (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) :
        OracleComp (RegistrationNativeInterface.ModeSpec mode) _) (fun full => RegistrationNativeInterface.queryClass full = 3) bound := by
    intro bound positive
    exact (isQueryBoundP_query_iff ..).mpr positive
  have positive : RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) = 3 →
      0 < (if RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) = 3 then 1 else 0) := by
    intro hit
    simp only [hit, ite_true, Nat.one_pos]
  cases mode with
  | O => exact single _ positive
  | P =>
    change (simulateQ RegistrationNativeInterface.observeFull
      ((RegistrationNativeInterface.ModeSpec .P).query (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) :
        OracleComp (RegistrationNativeInterface.ModeSpec .P) _)).IsQueryBoundP _ _
    apply RawCtxSourceOpen.simulate_bound RegistrationNativeInterface.observeFull (fun full => RegistrationNativeInterface.queryClass full = 3)
      (fun full => RegistrationNativeInterface.queryClass full = 3) _ _ (single _ positive)
    intro full
    rcases full with (coin | command) | secrecy
    · simp only [RegistrationNativeInterface.observeFull]
      refine (isQueryBoundP_query_iff ..).mpr ?_
      intro hit
      simp [hit]
    · simp only [RegistrationNativeInterface.observeFull]
      refine (isQueryBoundP_query_bind_iff ..).mpr ⟨?_, fun _ => trivial⟩
      by_cases hit : RegistrationNativeInterface.queryClass (.inl (.inr command)) = 3
      · exact Or.inr (by simp [hit])
      · exact Or.inl hit
    · simp only [RegistrationNativeInterface.observeFull]
      refine (isQueryBoundP_query_iff ..).mpr ?_
      intro hit
      simp [hit]

private theorem original_accept (mode : PqxdhDeploymentInterface.Mode)
    (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) (ledger : RegistrationNativeLedger.State)
    (consistent : RegistrationNativeLedger.Consistent ledger)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode).Range query × RegistrationNativeLedger.State)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds
      mode query).run ledger)) :
    RegistrationNativeLedger.Consistent result.2 ∧
      RegistrationNativeParsedTargetCaps.classCount 3 result.2.transcript ≤ RegistrationNativeParsedTargetCaps.classCount 3 ledger.transcript +
        (if RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) = 3 then 1 else 0) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler, QueryImpl.apply_compose] at reached
  rw [← QueryImpl.simulateQ_mapStateTBase_run] at reached
  have inner := simulate_support RegistrationNativePlatformPublicAdapterLedgerCompile.lower _ result reached
  exact ⟨RegistrationNativeLedger.program_consistent crypto codec serverKid bounds _ ledger consistent result inner,
    RegistrationNativeParsedTargetCaps.ledger_count crypto codec serverKid bounds 3 _ _ (upper_accept mode query) ledger result inner⟩

end ledger

/-- The accept count of the erased native transcript is the number of its accept-class entries. -/
theorem accept_erase (entries : List RegistrationNativeInterface.Entry) :
    PqxdhDeploymentTranscript.acceptCount (entries.map RegistrationNativeInterface.Entry.erase) =
      RegistrationNativeParsedTargetCaps.classCount 3 entries := by
  unfold PqxdhDeploymentTranscript.acceptCount RegistrationNativeParsedTargetCaps.classCount
  rw [List.countP_map]
  refine List.countP_congr fun entry _ => ?_
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · simp [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.queryClass, RegistrationNativeInterface.eraseQuery,
      RegistrationNativeInterface.eraseCore, PqxdhDeploymentInterface.queryClass]
  · cases command <;> simp [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.queryClass,
      RegistrationNativeInterface.eraseQuery, RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand,
      PqxdhDeploymentInterface.queryClass]
  · cases secrecy <;> simp [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.queryClass,
      RegistrationNativeInterface.eraseQuery, PqxdhDeploymentInterface.queryClass]

/-- The accept cost of a record-model query: one for a public accept-class query, zero otherwise. -/
private def acceptCost (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain ⊕
    RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) : Nat :=
  if RegistrationNativePlatformPublicAdapterLiveFsEvents.publicKind 3 query = true then 1 else 0

private def AcceptInv (k : Nat) (ledger : RegistrationNativeLedger.State) : Prop :=
  RegistrationNativeLedger.Consistent ledger ∧ RegistrationNativeParsedTargetCaps.classCount 3 ledger.transcript ≤ k

variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)


open RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel (State Spec)
variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)


local notation "TraceState" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.State (n := n) configuration created credential
local notation "SnapshotT" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) configuration created credential

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem note_mem (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential)
    (past : List SnapshotT) (snapshot : SnapshotT)
    (present : snapshot ∈ RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note configuration created credential
      currentScope query before past) :
    snapshot ∈ past ∨ ∃ selected, currentScope = some selected ∧ snapshot.scope = selected := by
  rcases currentScope with _ | selected
  · exact Or.inl present
  · simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note] at present
    split at present
    · rcases List.mem_append.mp present with old | added
      · exact Or.inl old
      · exact Or.inr ⟨selected, rfl, by rw [List.mem_singleton.mp added]⟩
    · exact Or.inl present

private theorem trace_mem {X : Type} (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec X) (before : TraceState) :
    ∀ result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep configuration created
      credential correct currentScope) work).run before),
      ∀ snapshot ∈ result.2.2, snapshot ∈ before.2 ∨ ∃ selected, currentScope = some selected ∧ snapshot.scope = selected :=
  preserved _ (fun current : TraceState => ∀ snapshot ∈ current.2, snapshot ∈ before.2 ∨
      ∃ selected, currentScope = some selected ∧ snapshot.scope = selected)
    (fun query current held result reached snapshot present => by
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep, StateT.run, support_map,
        Set.mem_image] at reached
      obtain ⟨actual, _, rfl⟩ := reached
      rcases note_mem configuration created credential currentScope query current.1 current.2 snapshot present with old | added
      · exact held snapshot old
      · exact Or.inr added)
    work before (fun snapshot present => Or.inl present)

private theorem record_inl (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) (before : State (n := n) configuration created credential)
    (result : (Spec (source := source) (KemSK := KemSK) mode).Range (.inl query) × State (n := n) configuration created credential)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
      configuration created credential correct serverKid bounds mode (.inl query)).run before)) :
    ∃ actual ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep configuration created
        credential correct (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.scope configuration created credential
          query before))
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler setup.source.crypto codecTerm serverKid bounds mode
          query).run before.1)).run before.2),
      actual.1 ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler setup.source.crypto codecTerm
        serverKid bounds mode query).run before.1) ∧ result.2 = (actual.1.2, actual.2) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler,
    QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run, StateT.mk, support_map] at reached
  obtain ⟨actual, called, same⟩ := reached
  cases same
  refine ⟨actual, called, ?_, rfl⟩
  apply OracleComp.support_simulateQ_run'_subset (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep
    configuration created credential correct (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.scope configuration
      created credential query before)) _ before.2
  rw [StateT.run'_eq, support_map]
  exact Set.mem_image_of_mem Prod.fst called

private theorem record_inr (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : State (n := n) configuration created credential)
    (result : (Spec (source := source) (KemSK := KemSK) mode).Range (.inr request) × State (n := n) configuration created credential)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
      configuration created credential correct serverKid bounds mode (.inr request)).run before)) :
    result.2.1 = before.1 ∧ result.2.2.2 = before.2.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.read,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.delegate,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.readOperation,
    StateT.run, map_pure, mem_support_pure_iff] at reached
  cases reached
  exact ⟨rfl, rfl⟩

/-- The ledger-test invariant: an admitted test has count at least one, and every test snapshot was taken while a test was admitted, on the first test's handle as long as only one test was admitted. -/
private def GuardInv (ledger : RegistrationNativeLedger.State) (snapshots : List SnapshotT) : Prop :=
  (∀ session, ledger.ledger.test = some session → 1 ≤ session.count) ∧
    ∀ snapshot ∈ snapshots, ∃ session, ledger.ledger.test = some session ∧
      (session.count = 1 → snapshot.scope.handle = session.first)

private theorem guard_step (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (query : (Spec (source := source) (KemSK := KemSK) mode).Domain) (before : State (n := n) configuration created credential)
    (prior : GuardInv configuration created credential before.1 before.2.2)
    (result : (Spec (source := source) (KemSK := KemSK) mode).Range query × State (n := n) configuration created credential)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
      configuration created credential correct serverKid bounds mode query).run before)) :
    GuardInv configuration created credential result.2.1 result.2.2.2 := by
  rcases query with query | request
  · obtain ⟨actual, called, ledgerReached, same⟩ := record_inl configuration created credential correct serverKid bounds mode query
      before result reached
    have snaps := trace_mem configuration created credential correct _ _ before.2 actual called
    rw [same]
    dsimp only
    obtain ⟨inner, innerReached, innerSame⟩ := original_reduce setup.source.crypto codecTerm serverKid bounds mode query before.1
      actual.1 ledgerReached
    have quiet : actual.1.2.ledger.test = before.1.ledger.test →
        (∀ selected, RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.scope configuration created credential
          query before ≠ some selected) →
        GuardInv configuration created credential actual.1.2 actual.2.2 := by
      intro kept unscopedEq
      refine ⟨fun session found => prior.1 session (kept.symm.trans found), fun snapshot present => ?_⟩
      rcases snaps snapshot present with old | ⟨selected, scopedEq, _⟩
      · obtain ⟨session, found, handled⟩ := prior.2 snapshot old
        exact ⟨session, kept.trans found, handled⟩
      · exact absurd scopedEq (unscopedEq selected)
    rcases query with core | (⟨handle, left, right⟩ | ⟨handle, length⟩)
    · refine quiet ?_ (fun selected => by simp [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.scope])
      rw [← innerSame]
      exact ledger_core setup.source.crypto codecTerm serverKid bounds _ before.1 inner innerReached
    · by_cases rejected : ¬ PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right) ∨
          ∃ session, before.1.ledger.test = some session ∧ ¬ PqxdhDeploymentSecrecy.SameSession setup.source.crypto codecTerm serverKid
            before.1.ledger.transcript session.first handle
      · obtain ⟨value, equal, kept⟩ := ledger_rejected setup.source.crypto codecTerm serverKid bounds handle _ _ before.1 rejected
        obtain ⟨final, finalEqual, finalSame⟩ := original_pure setup.source.crypto codecTerm serverKid bounds mode
          (.test handle left right) before.1 value equal
        rw [finalEqual] at called
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at called
        subst called
        dsimp only
        rw [finalSame]
        refine ⟨fun session found => prior.1 session (kept.symm.trans found), fun snapshot present => ?_⟩
        obtain ⟨session, found, handled⟩ := prior.2 snapshot present
        exact ⟨session, kept.trans found, handled⟩
      · have admitted : PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right) := by
          by_contra refused
          exact rejected (Or.inl refused)
        have sameAll : ∀ session, before.1.ledger.test = some session → PqxdhDeploymentSecrecy.SameSession setup.source.crypto
            codecTerm serverKid before.1.ledger.transcript session.first handle := by
          intro session chosen
          by_contra other
          exact rejected (Or.inr ⟨session, chosen, other⟩)
        cases chosen : before.1.ledger.test with
        | none =>
          obtain ⟨bit, first⟩ := ledger_first setup.source.crypto codecTerm serverKid bounds handle _ _ before.1 admitted chosen inner
            innerReached
          rw [innerSame] at first
          refine ⟨fun session found => ?_, fun snapshot present => ⟨_, first, fun _ => ?_⟩⟩
          · rw [first] at found
            cases found
            exact Nat.le_refl 1
          · rcases snaps snapshot present with old | ⟨selected, scopedEq, named⟩
            · obtain ⟨session, found, _⟩ := prior.2 snapshot old
              rw [chosen] at found
              cases found
            · simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.scope, Option.some.injEq] at scopedEq
              subst scopedEq
              rw [named]
        | some session =>
          have again := ledger_again setup.source.crypto codecTerm serverKid bounds handle _ _ before.1 admitted session chosen
            (sameAll session chosen) inner innerReached
          rw [innerSame] at again
          have positive := prior.1 session chosen
          refine ⟨fun next found => ?_, fun snapshot _ => ⟨_, again, fun one => ?_⟩⟩
          · rw [again] at found
            cases found
            show 1 ≤ session.count + 1
            omega
          · have counted : session.count + 1 = 1 := one
            omega
    · refine quiet ?_ (fun selected => by simp [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.scope])
      rw [← innerSame]
      exact ledger_fresh setup.source.crypto codecTerm serverKid bounds handle length before.1 inner innerReached
  · obtain ⟨keptLedger, keptSnapshots⟩ := record_inr configuration created credential correct serverKid bounds mode request
      before result reached
    rw [keptLedger, keptSnapshots]
    exact prior

private theorem accept_step (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (query : (Spec (source := source) (KemSK := KemSK) mode).Domain) (k : Nat) (before : State (n := n) configuration created credential)
    (prior : AcceptInv k before.1)
    (result : (Spec (source := source) (KemSK := KemSK) mode).Range query × State (n := n) configuration created credential)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
      configuration created credential correct serverKid bounds mode query).run before)) :
    AcceptInv (k + acceptCost query) result.2.1 := by
  rcases query with query | request
  · obtain ⟨actual, _, ledgerReached, same⟩ := record_inl configuration created credential correct serverKid bounds mode query
      before result reached
    have counted := original_accept setup.source.crypto codecTerm serverKid bounds mode query before.1 prior.1 actual.1 ledgerReached
    have cost : acceptCost (.inl query) =
        (if RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) = 3 then 1 else 0) := by
      simp [acceptCost, RegistrationNativePlatformPublicAdapterLiveFsEvents.publicKind]
    rw [same, cost]
    refine ⟨counted.1, ?_⟩
    have bound := prior.2
    dsimp only
    omega
  · obtain ⟨keptLedger, _⟩ := record_inr configuration created credential correct serverKid bounds mode request before result reached
    have cost : acceptCost (.inr request) = 0 := by
      simp [acceptCost, RegistrationNativePlatformPublicAdapterLiveFsEvents.publicKind]
    rw [keptLedger, cost, Nat.add_zero]
    exact prior

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- The ledger-test guard never narrows: on every supported initialized record run in which the ledger admitted exactly one test, every test snapshot is on the handle of the ledger's first admitted test. -/
theorem test_guard (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (result : A × State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds mode) work).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)))
    (single : RegistrationNativePlatformPublicAdapterLiveFsEvents.SingleTest result.2.1) :
    ∀ snapshot ∈ result.2.2.2,
      result.2.1.ledger.test.map PqxdhDeploymentSecrecy.TestState.first = some snapshot.scope.handle := by
  have start : GuardInv configuration ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned).1
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned).2.2 := by
    refine ⟨fun session found => ?_, fun snapshot present => by cases present⟩
    change (none : Option PqxdhDeploymentSecrecy.TestState) = some session at found
    cases found
  have invariant := preserved _ (fun current : State (n := n) configuration ready.initial.created ready.initial.credential =>
      GuardInv configuration ready.initial.created ready.initial.credential current.1 current.2.2)
    (fun query current held result reached => guard_step configuration ready.initial.created ready.initial.credential correct
      ready.initial.public.serverKeyId bounds mode query current held result reached) work _ start result supported
  intro snapshot present
  obtain ⟨session, found, handled⟩ := invariant.2 snapshot present
  have one : session.count = 1 := by
    simpa [RegistrationNativePlatformPublicAdapterLiveFsEvents.SingleTest, found] using single
  simpa [found] using (handled one).symm

/-- On every supported initialized record run of a client respecting the live budget, the final ledger transcript has at most `budget.accept` accept entries. -/
theorem accept_count (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (budget : Budget) (qRead : Nat)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects (source := source) (KemSK := KemSK) mode budget qRead work)
    (result : A × State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds mode) work).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned))) :
    PqxdhDeploymentTranscript.acceptCount result.2.1.ledger.transcript ≤ budget.accept := by
  have bound : work.IsQueryBoundP (fun query => acceptCost query = 1) (budget.cap 3) := by
    refine (isQueryBoundP_congr_pred (fun query => ?_)).mp (bounded.1 3)
    by_cases hit : RegistrationNativePlatformPublicAdapterLiveFsEvents.publicKind 3 query = true <;> simp [acceptCost, hit]
  have final := RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.counted
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration ready.initial.created
      ready.initial.credential correct ready.initial.public.serverKeyId bounds mode)
    acceptCost (fun query => by unfold acceptCost; split <;> omega)
    (fun k current => AcceptInv k current.1) (fun k d current held => ⟨held.1, by have := held.2; omega⟩)
    (fun query k current held result reached => accept_step configuration ready.initial.created ready.initial.credential correct
      ready.initial.public.serverKeyId bounds mode query k current held result reached)
    work (budget.cap 3) bound 0 (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial
      configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) ⟨rfl, Nat.le_of_eq rfl⟩
    result supported
  have consistent : result.2.1.ledger.transcript = result.2.1.transcript.map RegistrationNativeInterface.Entry.erase := final.1
  have cap : budget.cap 3 = budget.accept := by simp [PqxdhDeploymentInterface.Budget.cap]
  have counted := final.2
  rw [consistent, accept_erase]
  omega

/-- The accept coordinate never narrows: on every supported initialized record run of a client respecting the live budget, every snapshot linkage on the final ledger transcript has accept coordinate below `budget.accept`. -/
theorem accept_lt (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (budget : Budget) (qRead : Nat)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects (source := source) (KemSK := KemSK) mode budget qRead work)
    (result : A × State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds mode) work).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned))) :
    ∀ snapshot ∈ result.2.2.2, ∀ linked : RegistrationNativePlatformPublicAdapterLiveFsWitness.Link,
      RegistrationNativePlatformPublicAdapterLiveFsWitness.snapshotLink configuration ready.initial.created ready.initial.credential
        result.2.1.ledger.transcript snapshot = some linked → linked.accept < budget.accept := by
  intro snapshot _ linked found
  have counted := accept_count configuration correct objects ensureInit serverEd identityIndex identifier rng previous packet ready
    returned bounds mode budget qRead work bounded result supported
  simp only [RegistrationNativePlatformPublicAdapterLiveFsWitness.snapshotLink, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨session, _, linkFound⟩ := found
  obtain ⟨linkedSession, _, parsed, _, _⟩ := RegistrationNativePlatformPublicAdapterLiveFsWitness.link_builtFor _ _ _ _ _ _ session linked
    linkFound
  exact Nat.lt_of_lt_of_le
    (RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_lt_acceptCount _ _ linkedSession linked.accept parsed) counted

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyLedger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyLedger.accept_erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyLedger.accept_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyLedger.test_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyLedger.test_guard

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyLedger.accept_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyLedger.accept_count

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyLedger.accept_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyLedger.accept_lt
