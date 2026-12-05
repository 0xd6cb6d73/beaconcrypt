-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave
/-! Per-phase facts of the root/test-instrumented record handler of the control (S2 of the live forward-secrecy non-vacuity controls). Inserted live reads leave the ledger, the joint source/root state and the test snapshots unchanged. A non-Test query leaves the test snapshots unchanged. Every original query, and hence every counted read interleaving of an original program, erases to the original logged source run of that program from the erased incoming ledger and source carrier. A counted interleaving of a program without Test queries keeps the snapshot list. Statements hold for every HMAC. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary modeEmbed)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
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
open RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence (emitReads)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave (interleaveCount Lifted count_query_bind
  count_pure keep_of_allowed count_lifted emitReads_lifted)

/-- A public query other than a Test. -/
def NotTest (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) : Prop :=
  ∀ handle left right, query ≠ .inr (.test handle left right)

/-- Ordinary client programs issue no Test query. -/
theorem embed_notTest (work : OracleComp (Ordinary .P) A) :
    AllQueriesSatisfy (simulateQ (modeEmbed .P) work) NotTest := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, modeEmbed]
      exact (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨fun _ _ _ same => Sum.inl_ne_inr same, fun reply => ih _⟩

/-- A live read leaves the ledger, the joint source/root state and the test snapshots unchanged. -/
theorem read_keep (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (request : Request) (before : RootState (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
      created owned (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      serverKid bounds .P (.inr request)).run before),
      result.2.1 = before.1 ∧ result.2.2.1.1 = before.2.1.1 ∧ result.2.2.2 = before.2.2 := by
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
  exact ⟨rfl, rfl, rfl⟩

/-- A non-Test public query leaves the test snapshot list unchanged. -/
theorem notTest_keep (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) (plain : NotTest query)
    (before : RootState (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
      created owned (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      serverKid bounds .P (.inl query)).run before),
      result.2.2.2 = before.2.2 := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro result supported
  have quiet : RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.scope (Tagged sharedTag hmac) created owned
      query before = none := by
    rcases query with core | secrecy
    · rfl
    · cases secrecy with
      | test handle left right => exact absurd rfl (plain handle left right)
      | fresh handle length => rfl
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler, QueryImpl.flattenStateT,
    QueryImpl.mapStateTBase, StateT.run, StateT.mk, support_map, Set.mem_image, quiet] at supported
  obtain ⟨⟨⟨reply, ledger⟩, trace⟩, reached, rfl⟩ := supported
  exact PqxdhRecordLiftFlat.support_keep_oracle _ (fun current => current.2 = before.2.2)
    (fun lower current held next called => by
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep, StateT.run,
        support_map, Set.mem_image] at called
      obtain ⟨_, _, rfl⟩ := called
      exact held)
    _ before.2 rfl _ reached

/-- Inserted live reads leave the ledger, the joint source/root state and the test snapshots unchanged. -/
theorem reads_keep (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (requests : List Request) (before : RootState (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
      created owned (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      serverKid bounds .P) (emitReads (base := Full) requests)).run before),
      result.2.1 = before.1 ∧ result.2.2.1.1 = before.2.1.1 ∧ result.2.2.2 = before.2.2 := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  refine keep_of_allowed _ (Lifted (fun _ => False))
    (fun current : RootState (n := n) sharedTag hmac created owned =>
      current.1 = before.1 ∧ current.2.1.1 = before.2.1.1 ∧ current.2.2 = before.2.2) ?_ _ ?_ before ?_
  · intro query allowed current held result called
    cases query with
    | inl query => exact absurd allowed id
    | inr request =>
      obtain ⟨same, sameBase, sameSnapshots⟩ := read_keep sharedTag hmac created owned serverKid bounds request current result called
      exact ⟨same.trans held.1, sameBase.trans held.2.1, sameSnapshots.trans held.2.2⟩
  · exact emitReads_lifted _ requests
  · exact ⟨rfl, rfl, rfl⟩

/-- A counted read interleaving of a program without Test queries keeps the test snapshot list. -/
theorem phase_keep (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (beforeQuery : Nat → List Request) (work : OracleComp Full A) (plain : AllQueriesSatisfy work NotTest) (cursor : Nat)
    (before : RootState (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
      created owned (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      serverKid bounds .P) (interleaveCount beforeQuery work cursor)).run before),
      result.2.2.2 = before.2.2 := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  refine keep_of_allowed _ (Lifted NotTest)
    (fun current : RootState (n := n) sharedTag hmac created owned => current.2.2 = before.2.2) ?_ _ ?_ before ?_
  · intro query allowed current held result called
    cases query with
    | inl query => exact (notTest_keep sharedTag hmac created owned serverKid bounds query allowed current result called).trans held
    | inr request => exact (read_keep sharedTag hmac created owned serverKid bounds request current result called).2.2.trans held
  · exact count_lifted _ beforeQuery work plain cursor
  · rfl

/-- One original public query of the instrumented handler erases to the original logged source run of that query from the erased incoming ledger and source carrier. -/
theorem query_erase (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain)
    (before : RootState (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ result ∈ support (((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
      created owned (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      created.server.server.metadata.sender bounds .P) (.inl query)).run before),
      ((result.1, result.2.1), result.2.2.1.1.1) ∈ support
        (RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom sharedTag hmac created owned bounds before.1
          (liftM (Full.query query)) before.2.1.1.1) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro result supported
  have erased := RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.query_erase (Tagged sharedTag hmac)
    created owned (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
    created.server.server.metadata.sender bounds .P (.inl query) before
  have mapped : Prod.map id (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.erase (Tagged sharedTag hmac)
      created owned) result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.original
        (Tagged sharedTag hmac) created owned created.server.server.metadata.sender bounds .P (.inl query)).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.erase (Tagged sharedTag hmac) created owned before)) := by
    rw [← erased, support_map]
    exact ⟨result, supported, rfl⟩
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.original, QueryImpl.flattenStateT,
    QueryImpl.mapStateTBase, StateT.run, StateT.mk, support_map, Set.mem_image,
    RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.handler] at mapped
  obtain ⟨⟨⟨reply, ledger⟩, logged⟩, reached, same⟩ := mapped
  have zero := RegistrationNativePlatformPublicAdapterRecordReachabilityReadInterleave.source_erasure sharedTag hmac created owned
    (fun _ => []) (fun _ => []) ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler
      (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire) created.server.server.metadata.sender
      bounds .P query).run before.1) 0 before.2.1.1.1 before.2.1.2.1.history
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityReadInterleave.zero_insertion] at zero
  unfold RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom
  rw [simulateQ_spec_query, ← zero, support_map]
  refine ⟨((reply, ledger), logged), reached, ?_⟩
  rcases result with ⟨value, ledger', trace'⟩
  simp only [Prod.map, id_eq, RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.erase,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.eraseTrace, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  rfl

/-- A counted read interleaving of an original program erases to the original logged source run of that program from the erased incoming ledger and source carrier. -/
theorem phase_erase (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (beforeQuery : Nat → List Request) (work : OracleComp Full A) (cursor : Nat)
    (before : RootState (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
      created owned (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      created.server.server.metadata.sender bounds .P) (interleaveCount beforeQuery work cursor)).run before),
      ((result.1.1, result.2.1), result.2.2.1.1.1) ∈ support
        (RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom sharedTag hmac created owned bounds before.1
          work before.2.1.1.1) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  induction work using OracleComp.inductionOn generalizing cursor before with
  | pure value =>
      intro result supported
      rw [count_pure, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst supported
      rw [RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.run_pure]
      exact mem_support_pure_iff _ _ |>.mpr rfl
  | query_bind query next ih =>
      intro result supported
      rw [count_query_bind] at supported
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_spec_query] at supported
      obtain ⟨afterReads, readsSupport, called, querySupport, rest⟩ := supported
      obtain ⟨sameLedger, sameBase, _⟩ := reads_keep sharedTag hmac created owned created.server.server.metadata.sender bounds
        (beforeQuery cursor) before afterReads readsSupport
      have step := query_erase sharedTag hmac created owned bounds query afterReads.2 called querySupport
      rw [sameLedger, sameBase] at step
      rw [RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.run_bind, mem_support_bind_iff]
      exact ⟨_, step, ih called.1 (cursor + 1) called.2 result rest⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.NotTest' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.NotTest

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.embed_notTest' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.embed_notTest

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.read_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.read_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.notTest_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.notTest_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.reads_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.reads_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.phase_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.phase_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.query_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.phase_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.phase_erase
