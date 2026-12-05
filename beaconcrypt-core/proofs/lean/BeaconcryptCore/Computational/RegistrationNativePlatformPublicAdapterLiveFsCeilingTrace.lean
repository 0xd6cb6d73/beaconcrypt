-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitnessFloor
/-! The finite lineage depth of the live forward-secrecy event never excludes an execution allowed by the adversary's budget. On the root/test-instrumented ordinary record model (`LiveDisclosureRootRecordModel`), started from the literal cold constructor, the ceiling invariant "every native Server peer and established Beacon World kernel has sending counter at most `1 + k`" holds for the current state and for the pre-send state kept in every test snapshot, where `k` is the number of public Server sends, Beacon sends, tests and fresh queries made so far. The cold World has no kernel at all. Each lower callback raises the ceiling by at most its own send-attempt cost (`LiveFsCeilingRegistration.query`), each public query makes at most its own send cost of lower send attempts (`LiveFsCeilingCount.original_step`), live reads change no source state, and under `LiveRespects` the counted public queries are at most `budget.sends` (`LiveFsCeilingCount.sends_bound`). Hence every tested record kernel has sending counter at most `budget.sends + 1`, strictly below `depthBound budget = budget.sends + 2`: the depth guard of the concrete witness (`LiveFsWitness.witness`) never fails on a supported run. These are operational facts of the actual source execution, not cryptographic bounds. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingTrace
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhDeploymentInterface (Budget)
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
open RegistrationNativePlatformPublicAdapterLiveFsCeilingRegistration (Invariant lowCost)
open RegistrationNativePlatformPublicAdapterLiveFsCeilingCount (counted publicCost recordCost)
local notation "TraceState" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.State (n := n) configuration created credential

/-- The sending-counter ceiling on the current source state of a record trace and on the pre-send source state of every test snapshot. -/
def TraceCeiling (ceiling : Nat) (current : TraceState) : Prop :=
  Invariant configuration created credential ceiling current.1.1.1 ∧
    ∀ snapshot ∈ current.2, Invariant configuration created credential ceiling snapshot.before.1

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem trace_mono (low high : Nat) (ordered : low ≤ high) (current : TraceState)
    (prior : TraceCeiling configuration created credential low current) :
    TraceCeiling configuration created credential high current :=
  ⟨RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.mono low high ordered _ prior.1,
    fun snapshot present => RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.mono low high ordered _ (prior.2 snapshot present)⟩

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)

private theorem source_step (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (ceiling : Nat) (birth : 1 ≤ ceiling)
    (before : TraceState)
    (prior : TraceCeiling configuration created credential ceiling before)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × TraceState)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep
      configuration created credential correct currentScope query).run before)) :
    TraceCeiling configuration created credential (ceiling + lowCost query) result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep, StateT.run, Functor.map_map, support_map,
    Set.mem_image] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  have logged : (actual.1, actual.2.1) ∈ support ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler
      configuration created credential query).run before.1.1.1) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_base configuration created credential correct query before.1.1,
      support_map]
    exact ⟨actual, called, rfl⟩
  have raised : ceiling ≤ ceiling + lowCost query := Nat.le_add_right _ _
  refine ⟨RegistrationNativePlatformPublicAdapterLiveFsCeilingRegistration.query configuration created credential query
    before.1.1.1 actual.2.1 actual.1 ceiling birth prior.1 logged, ?_⟩
  intro snapshot present
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note] at present
  split at present
  · exact RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.mono _ _ raised _ (prior.2 snapshot present)
  · split at present
    · rcases List.mem_append.mp present with old | added
      · exact RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.mono _ _ raised _ (prior.2 snapshot old)
      · rw [List.mem_singleton.mp added]
        exact RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.mono _ _ raised _ prior.1
    · exact RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.mono _ _ raised _ (prior.2 snapshot present)

/-- Every original record/test/fresh/read query of the root/test-instrumented record model raises the trace ceiling by at most its public send cost. -/
theorem query (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (selected : (Spec (source := source) (KemSK := KemSK) mode).Domain) (count : Nat)
    (before : State (n := n) configuration created credential)
    (prior : TraceCeiling configuration created credential (1 + count) before.2)
    (result : (Spec (source := source) (KemSK := KemSK) mode).Range selected × State (n := n) configuration created credential)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
      configuration created credential correct serverKid bounds mode selected).run before)) :
    TraceCeiling configuration created credential (1 + (count + recordCost selected)) result.2.2 := by
  cases selected with
  | inl selected =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler,
      QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run, StateT.mk, support_map] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    exact counted (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep configuration created credential correct
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.scope configuration created credential selected before))
      lowCost RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.low_unit
      (fun k current => TraceCeiling configuration created credential (1 + k) current)
      (fun k d current held => trace_mono configuration created credential _ _ (by omega) current held)
      (fun low k current held reached called => by
        have raised := source_step configuration created credential correct _ low (1 + k) (by omega) current held reached called
        rwa [Nat.add_assoc] at raised)
      _ (publicCost selected)
      (RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.original_step setup.source.crypto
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

/-- Every adaptive record-model client respecting the live budget keeps the trace ceiling `1 + budget.sends`. -/
theorem program (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (budget : Budget) (qRead : Nat)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects (source := source) (KemSK := KemSK) mode budget qRead work)
    (before : State (n := n) configuration created credential) (result : A × State (n := n) configuration created credential)
    (prior : TraceCeiling configuration created credential 1 before.2)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
      configuration created credential correct serverKid bounds mode) work).run before)) :
    TraceCeiling configuration created credential (1 + budget.sends) result.2.2 := by
  have counted_run := counted (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
      configuration created credential correct serverKid bounds mode)
    recordCost RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.record_unit
    (fun k current => TraceCeiling configuration created credential (1 + k) current.2)
    (fun k d current held => trace_mono configuration created credential _ _ (by omega) current.2 held)
    (fun selected k current held reached called =>
      query configuration created credential correct serverKid bounds mode selected k current held reached called)
    work budget.sends (RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.sends_bound mode budget qRead work bounded)
    0 before (by simpa using prior) result supported
  simpa using counted_run

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Under the maintained Carrier of a snapshot's pre-send source state, every tested source record kernel is bounded by the native World ceiling. -/
theorem snapshot_kernel (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) configuration created credential)
    (ceiling : Nat) (bounded : Invariant configuration created credential ceiling snapshot.before.1)
    (kernel : ratchet.concrete.ConcreteRatchetKernel)
    (found : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.kernel configuration created credential snapshot = some kernel) :
    kernel.refined.control.send_sequence.val ≤ ceiling :=
  RegistrationNativePlatformPublicAdapterLiveFsCeilingSource.to_source credential configuration.view configuration.views created
    snapshot.before.1.1.1.1 snapshot.before.1.1.2.base ceiling bounded _ kernel found

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
include objects ensureInit serverEd in
private theorem cold (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.WorldCeiling 1 ready.initial.state.server.world.world.1 := by
  have covered := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInitialization.world setup configuration.generator configuration.view
    configuration.views objects ensureInit serverEd configuration.mlGeneration configuration.edGetter configuration.mlGetter
      previous identityIndex identifier rng packet ready returned
  constructor
  · intro server present key peer selected
    obtain ⟨origin, impossible⟩ := covered.1.1 server present key peer selected
    change none = some origin at impossible
    cases impossible
  · intro owner shell kernel phase
    obtain ⟨origin, impossible⟩ := covered.1.2 owner shell kernel phase
    change none = some origin at impossible
    cases impossible

/-- Depth never narrows: on every supported initialized record run of a client respecting the live budget, every test snapshot's tested record kernel has sending counter below `depthBound budget = budget.sends + 2`. -/
theorem depth_lt (previous : P)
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
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)))
    (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) configuration
      ready.initial.created ready.initial.credential)
    (present : snapshot ∈ result.2.2.2)
    (origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin)
    (current : ratchet.concrete.ConcreteRatchetKernel)
    (chosen : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected configuration ready.initial.created
      ready.initial.credential snapshot = some (origin, current)) :
    current.refined.control.send_sequence.val < RegistrationNativePlatformPublicAdapterLiveFsEvents.depthBound budget := by
  have start : TraceCeiling configuration ready.initial.created ready.initial.credential 1
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned).2 := by
    refine ⟨?_, fun snapshot present => by cases present⟩
    exact cold configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned
  have ceiling := program configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds mode
    budget qRead work bounded _ result start supported
  have below := snapshot_kernel configuration ready.initial.created ready.initial.credential snapshot (1 + budget.sends)
    (ceiling.2 snapshot present) current
    (RegistrationNativePlatformPublicAdapterLiveFsWitness.selected_kernel configuration ready.initial.created ready.initial.credential
      snapshot origin current chosen)
  simp only [RegistrationNativePlatformPublicAdapterLiveFsEvents.depthBound]
  omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingTrace.TraceCeiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingTrace.TraceCeiling

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingTrace.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingTrace.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingTrace.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingTrace.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingTrace.snapshot_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingTrace.snapshot_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingTrace.depth_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingTrace.depth_lt
