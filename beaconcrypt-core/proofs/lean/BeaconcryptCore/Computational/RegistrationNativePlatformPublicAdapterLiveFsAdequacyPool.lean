-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPoolStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandlesStartup
/-! The KEM creation coordinate of the live forward-secrecy event never excludes an execution allowed by the adversary's budget. On the root/test-instrumented ordinary record model (`LiveDisclosureRootRecordModel`), started from the literal cold constructor, the pool invariant "the private KEM pool of the native source state has at most `k` keys" holds for the current state and for the pre-send state kept in every test snapshot, where `k` is the number of public Beacon constructor queries made so far. The supported physical constructor starts with an empty pool. Each lower callback adds at most one key, and only a constructor callback adds one (`logged_pool`, module `LiveFsAdequacyPoolStep`); each public query issues a constructor callback only if it is itself a constructor query (`LiveFsClientClassBills.original_step` at class one, whose wrapper bill is one for class one and zero for every other class, including tests and fresh queries); live reads change no source state; and under `LiveRespects` the public constructor queries are at most `budget.create`. Hence every snapshot's native pool has at most `budget.create` keys. Since the creation coordinate of the KEM linkage (`LiveFsWitness.link`) is the index of an existing key of exactly that pool, it is below `budget.create + 1 = budget.capacity`: the creation guard of the concrete witness (`LiveFsWitness.witness`) never fails on a supported run. These are operational facts of the actual source execution, not cryptographic bounds. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterLiveFsClientClassBills (LowKind)

/-- The constructor cost of one lower callback: one for a Beacon constructor callback, zero otherwise. -/
def lowCreate (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) : Nat :=
  if LowKind 1 query then 1 else 0

/-- The constructor cost of an original public query: one for a Beacon constructor query (class one), zero otherwise. -/
def publicCreate (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) : Nat :=
  if RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) = 1 then 1 else 0

/-- The constructor cost of a record-model query: the public constructor cost, and zero for every live read. -/
def recordCreate {source : RegistrationNativeMldsa.Source} {KemSK : Type} {mode : PqxdhDeploymentInterface.Mode} :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) mode).Domain → Nat
  | .inl query => publicCreate query
  | .inr _ => 0

private theorem wrap_one (bounds : PqxdhDeploymentInterface.FreshBounds) (full : Fin 14) :
    PqxdhDeploymentCompileSecrecy.wrapCost bounds 1 full = if full = 1 then 1 else 0 := by
  unfold PqxdhDeploymentCompileSecrecy.wrapCost
  by_cases same : full = 1
  · subst same
    rfl
  · simp only [same, ↓reduceIte]
    have other : full.val ≠ 1 := fun equal => same (Fin.ext equal)
    split_ifs <;> simp_all

/-- Every original public query, compiled through the literal mode wrapper, ledger and lowering from any ledger state, issues a lower constructor callback at most once, and only if it is a public constructor query. -/
theorem original_create (crypto : Pqxdh.Crypto) {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) (ledger : RegistrationNativeLedger.State) :
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds mode query).run
      ledger).IsQueryBoundP (fun low => lowCreate low = 1) (publicCreate query) := by
  have bill := RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.original_step crypto codec serverKid bounds mode 1 query ledger
  rw [wrap_one] at bill
  refine (isQueryBoundP_congr_pred (fun low => ?_)).mp bill
  by_cases hit : LowKind 1 low <;> simp [lowCreate, hit]

/-- Under the live resource predicate, every execution path of the record-model client makes at most `budget.create` public constructor queries. -/
theorem creates_bound {source : RegistrationNativeMldsa.Source} {KemSK Value : Type} (mode : PqxdhDeploymentInterface.Mode)
    (budget : Budget) (qRead : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) mode) Value)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects (source := source) (KemSK := KemSK) mode budget qRead work) :
    work.IsQueryBoundP (fun query => recordCreate (source := source) (KemSK := KemSK) (mode := mode) query = 1) budget.create := by
  have kind : work.IsQueryBoundP (fun query => RegistrationNativePlatformPublicAdapterLiveFsEvents.publicKind 1 query = true)
      budget.create := bounded.1 1
  refine (isQueryBoundP_congr_pred (fun query => ?_)).mp kind
  rcases query with query | request
  · by_cases hit : RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) = 1 <;>
      simp [RegistrationNativePlatformPublicAdapterLiveFsEvents.publicKind, recordCreate, publicCreate, hit]
  · simp [RegistrationNativePlatformPublicAdapterLiveFsEvents.publicKind, recordCreate]

/-- Every record-model query has constructor cost at most one. -/
theorem record_create_unit {source : RegistrationNativeMldsa.Source} {KemSK : Type} {mode : PqxdhDeploymentInterface.Mode}
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) mode).Domain) :
    recordCreate query ≤ 1 := by
  rcases query with query | request
  · simp only [recordCreate, publicCreate]
    split <;> omega
  · exact Nat.zero_le _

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
open RegistrationNativePlatformPublicAdapterLiveFsCeilingCount (counted)
local notation "TraceState" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.State (n := n) configuration created credential

/-- The KEM pool bound on the current source state of a record trace and on the pre-send source state of every test snapshot. -/
def TracePool (count : Nat) (current : TraceState) : Prop :=
  current.1.1.1.1.1.1.1.pool.keys.length ≤ count ∧
    ∀ snapshot ∈ current.2, (RegistrationNativePlatformPublicAdapterLiveFsWitness.native configuration created credential
      snapshot).pool.keys.length ≤ count

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem trace_mono (low high : Nat) (ordered : low ≤ high) (current : TraceState)
    (prior : TracePool configuration created credential low current) :
    TracePool configuration created credential high current :=
  ⟨Nat.le_trans prior.1 ordered, fun snapshot present => Nat.le_trans (prior.2 snapshot present) ordered⟩

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)

private theorem source_step (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (count : Nat)
    (before : TraceState)
    (prior : TracePool configuration created credential count before)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × TraceState)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep
      configuration created credential correct currentScope query).run before)) :
    TracePool configuration created credential (count + lowCreate query) result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep, StateT.run, Functor.map_map, support_map,
    Set.mem_image] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  have logged : (actual.1, actual.2.1) ∈ support ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler
      configuration created credential query).run before.1.1.1) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_base configuration created credential correct query before.1.1,
      support_map]
    exact ⟨actual, called, rfl⟩
  have raised : count ≤ count + lowCreate query := Nat.le_add_right _ _
  refine ⟨logged_pool configuration created credential query before.1.1.1 (actual.1, actual.2.1) count prior.1 logged, ?_⟩
  intro snapshot present
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note] at present
  split at present
  · exact Nat.le_trans (prior.2 snapshot present) raised
  · split at present
    · rcases List.mem_append.mp present with old | added
      · exact Nat.le_trans (prior.2 snapshot old) raised
      · rw [List.mem_singleton.mp added]
        exact Nat.le_trans prior.1 raised
    · exact Nat.le_trans (prior.2 snapshot present) raised

/-- Every original record/test/fresh/read query of the root/test-instrumented record model raises the trace pool bound by at most its public constructor cost. -/
theorem query (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (selected : (Spec (source := source) (KemSK := KemSK) mode).Domain) (count : Nat)
    (before : State (n := n) configuration created credential)
    (prior : TracePool configuration created credential count before.2)
    (result : (Spec (source := source) (KemSK := KemSK) mode).Range selected × State (n := n) configuration created credential)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
      configuration created credential correct serverKid bounds mode selected).run before)) :
    TracePool configuration created credential (count + recordCreate selected) result.2.2 := by
  cases selected with
  | inl selected =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler,
      QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run, StateT.mk, support_map] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    exact counted (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep configuration created credential correct
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.scope configuration created credential selected before))
      lowCreate (fun low => by simp only [lowCreate]; split <;> omega)
      (fun k current => TracePool configuration created credential k current)
      (fun k d current held => trace_mono configuration created credential _ _ (by omega) current held)
      (fun low k current held reached called => source_step configuration created credential correct _ low k current held reached called)
      _ (publicCreate selected)
      (original_create setup.source.crypto
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        serverKid bounds mode selected before.1)
      count before.2 prior actual called
  | inr request =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.read,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.delegate,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.readOperation,
      StateT.run, map_pure, mem_support_pure_iff] at supported
    cases supported
    exact prior

/-- Every adaptive record-model client respecting the live budget keeps the trace pool bound `budget.create` from an empty pool. -/
theorem program (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (budget : Budget) (qRead : Nat)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects (source := source) (KemSK := KemSK) mode budget qRead work)
    (before : State (n := n) configuration created credential) (result : A × State (n := n) configuration created credential)
    (prior : TracePool configuration created credential 0 before.2)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
      configuration created credential correct serverKid bounds mode) work).run before)) :
    TracePool configuration created credential budget.create result.2.2 := by
  have counted_run := counted (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
      configuration created credential correct serverKid bounds mode)
    recordCreate record_create_unit
    (fun k current => TracePool configuration created credential k current.2)
    (fun k d current held => trace_mono configuration created credential _ _ (by omega) current.2 held)
    (fun selected k current held reached called =>
      query configuration created credential correct serverKid bounds mode selected k current held reached called)
    work budget.create (creates_bound mode budget qRead work bounded)
    0 before prior result supported
  simpa using counted_run

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)
local notation "WorldM" => StateT (PqxdhRecordLiftWorld.State n) ProbComp

include objects serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem initial_empty (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    ready.initial.state.pool.keys = [] := by
  let : AdapterBeaconConstructorRequestMonad.Operations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.generators (n := n)
  let : CryptoOperations (RustT WorldM) := RegistrationNativePlatformPublicAdapterInitialization.cryptography (n := n)
  let : ChildOperations (RustT WorldM) := RegistrationNativePlatformPublicAdapterInitialization.children (n := n)
  let : LocalOperations (RustT WorldM) := RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
  have supported := (RegistrationNativePlatformPublicAdapterInitializationPhysical.receipt
    setup configuration.generator configuration.view previous identityIndex identifier rng packet).property
  let signing := RegistrationNativePlatformPublicAdapterInitialization.signing (n := n) setup configuration.generator configuration.view
    ensureInit serverEd
  let mldsa := RegistrationNativePlatformPublicAdapterInitialization.mldsa (n := n) configuration.generator configuration.view
    configuration.mlGeneration
  obtain ⟨prepared, nextRng, before, after, _keys, finished⟩ :=
    AdapterServerConstructorRunnerSource.selected setup configuration.generator configuration.view configuration.views objects ensureInit
      signing mldsa identityIndex identifier rng packet.val.1 ready supported returned
  simp only [AdapterServerConstructorInitialized.finish, StateT.run, mem_support_bind_iff] at finished
  obtain ⟨installed, _installed, pinned, _pinned, finished⟩ := finished
  split at finished
  · simp only [mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at finished
    obtain ⟨equal, _after⟩ := finished
    subst ready
    rfl
  · simp only [mem_support_pure_iff, Prod.mk.injEq, reduceCtorEq, false_and] at finished

/-- Pool size: on every supported initialized record run of a client respecting the live budget, every test snapshot's native KEM pool has at most `budget.create` keys. -/
theorem snapshot_pool (previous : P)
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
    ∀ snapshot ∈ result.2.2.2,
      (RegistrationNativePlatformPublicAdapterLiveFsWitness.native configuration ready.initial.created ready.initial.credential
        snapshot).pool.keys.length ≤ budget.create := by
  have empty := initial_empty configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned
  have start : TracePool configuration ready.initial.created ready.initial.credential 0
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned).2 := by
    refine ⟨?_, fun snapshot present => by cases present⟩
    exact (by rw [empty]; rfl : ready.initial.state.pool.keys.length ≤ 0)
  exact (program configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds mode
    budget qRead work bounded _ result start supported).2

/-- The KEM creation coordinate never narrows: on every supported initialized record run of a client respecting the live budget, the creation index of every test snapshot's KEM linkage is below `budget.capacity = budget.create + 1`. -/
theorem creation_lt (previous : P)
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
        result.2.1.ledger.transcript snapshot = some linked →
      linked.creation < budget.capacity := by
  intro snapshot present linked found
  have pool := snapshot_pool configuration correct objects ensureInit serverEd identityIndex identifier rng previous packet ready returned
    bounds mode budget qRead work bounded result supported snapshot present
  simp only [RegistrationNativePlatformPublicAdapterLiveFsWitness.snapshotLink, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨session, _session, linkFound⟩ := found
  obtain ⟨_session, key, _accept, _encapsulated, row⟩ := RegistrationNativePlatformPublicAdapterLiveFsWitness.link_builtFor _ _ _ _ _ _ _
    linked linkFound
  have inside := (List.getElem?_eq_some_iff.mp row).1
  rw [List.length_map] at inside
  simp only [PqxdhDeploymentInterface.Budget.capacity]
  omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.lowCreate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.lowCreate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.publicCreate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.publicCreate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.recordCreate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.recordCreate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.original_create' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.original_create

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.creates_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.creates_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.record_create_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.record_create_unit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.TracePool' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.TracePool

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.snapshot_pool' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.snapshot_pool

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.creation_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.creation_lt
