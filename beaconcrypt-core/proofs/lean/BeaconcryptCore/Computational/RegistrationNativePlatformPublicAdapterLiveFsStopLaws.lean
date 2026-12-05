-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopAligned
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersStartup
/-! The per-query laws of the stop normalisation, derived for the actual record model, and the unconditional stop normalisation `stopped_share`: for every session coordinate `σ` and both events, `𝒟[shareGame σ w] {true} = 𝒟[stoppedShare σ w] {true}`.

The law invariant `Inv` of a record-model state is the consistency of the ledger projection (`RegistrationNativeLedger.Consistent`) and owner/KEM alignment (`KemTargetRoutingRoster.Aligned`) of the native state maintained by the trace and of every test snapshot (`TraceAligned`). Every actual ledger query keeps consistency and only appends to the original-ledger transcript (`ledger_step`, from `RegistrationNativeLedger.query_consistent`), hence so does every compiled public query (`original_ledger`). Every lower source callback of the instrumented trace keeps alignment through the joint root/source callback (`LiveFsStopAligned.joint`), records only the aligned pre-send state as a test snapshot and only advances the read-history clock (`trace_step`). Together these give the lower-query law (`record_step`); live reads change neither the ledger, nor the native state, nor the snapshots (`read_step`). The initialized state is consistent and aligned (`initial_inv`): the empty ledger is consistent, actual generated startup gives the roster alignment (`RegistrationNativeKemRosterAlignmentRun.start_holds`) and the owner invariants (`InitialPayloadSourceProtectionOwnersStartup.initialized`), and there is no snapshot yet. With `laws` and `initial_inv`, `LiveFsStop.stopped_share_of_laws` yields `stopped_share` with no premise beyond the parameters of the actual instrumented record profile. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws
open PqxdhDeploymentInterface (Budget Entry)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session)
open RegistrationNativePlatformPublicAdapterLiveFsStopRule
open RegistrationNativePlatformPublicAdapterLiveFsStopHandler
open RegistrationNativePlatformPublicAdapterLiveFsStop
open RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster (Aligned)

private theorem simulate_support {SourceTarget TargetIndex Result : Type}
    {sourceSpec : OracleSpec SourceTarget} {target : OracleSpec TargetIndex}
    (implementation : QueryImpl sourceSpec (OracleComp target)) (work : OracleComp sourceSpec Result) (result : Result)
    (supported : result ∈ support (simulateQ implementation work)) : result ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure value => simpa using supported
  | query_bind query continuation induction =>
      simp only [simulateQ_bind, simulateQ_query, mem_support_bind_iff] at supported
      obtain ⟨answer, _, rest⟩ := supported
      simp only [mem_support_bind_iff]
      exact ⟨answer, by simp, induction answer rest⟩

/-- Every actual ledger query keeps the ledger projection consistent and only extends the original-ledger transcript. -/
theorem ledger_step {Reader Response : Type} (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (query : RegistrationNativeInterface.FullSpec.Domain)
    (before : RegistrationNativeLedger.State) (consistent : RegistrationNativeLedger.Consistent before)
    (result : RegistrationNativeInterface.FullSpec.Range query × RegistrationNativeLedger.State)
    (supported : result ∈ support ((RegistrationNativeLedger.handler crypto codec serverKid bounds query).run before)) :
    RegistrationNativeLedger.Consistent result.2 ∧ before.ledger.transcript <+: result.2.ledger.transcript := by
  have kept := RegistrationNativeLedger.query_consistent crypto codec serverKid bounds query before consistent result supported
  refine ⟨kept, ?_⟩
  have appended : ∃ entry, result.2.transcript = before.transcript ++ [entry] := by
    cases query with
    | inl core =>
      rw [RegistrationNativeLedger.query_forward, support_map] at supported
      obtain ⟨reply, _, rfl⟩ := supported
      exact ⟨_, rfl⟩
    | inr secrecy =>
      rw [RegistrationNativeLedger.query_secrecy, support_map] at supported
      obtain ⟨inner, _, rfl⟩ := supported
      exact ⟨_, rfl⟩
  obtain ⟨entry, appendedEq⟩ := appended
  unfold RegistrationNativeLedger.Consistent at consistent kept
  rw [kept, consistent, appendedEq, List.map_append]
  exact List.prefix_append _ _

/-- Every actual compiled public query of the original ledger compiler keeps the ledger projection consistent and only extends the original-ledger transcript. -/
theorem original_ledger {Reader Response : Type} (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode).Domain)
    (before : RegistrationNativeLedger.State) (consistent : RegistrationNativeLedger.Consistent before)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode).Range query × RegistrationNativeLedger.State)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds
      mode query).run before)) :
    RegistrationNativeLedger.Consistent result.2 ∧ before.ledger.transcript <+: result.2.ledger.transcript := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler, QueryImpl.apply_compose] at supported
  exact PqxdhRecordLiftFlat.support_keep_oracle _
    (fun current => RegistrationNativeLedger.Consistent current ∧ before.ledger.transcript <+: current.ledger.transcript)
    (fun full current held next reached => by
      have inner := simulate_support _ _ _ (by simpa only [QueryImpl.mapStateTBase, StateT.run, StateT.mk] using reached)
      obtain ⟨kept, grows⟩ := ledger_step crypto codec serverKid bounds full current held.1 next inner
      exact ⟨kept, held.2.trans grows⟩)
    _ before ⟨consistent, List.prefix_refl _⟩ result supported

private theorem ranked_of_aligned {n : Nat} {I KemSK : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (native : RegistrationNativeExperiment.State n KemSK source)
    (aligned : Aligned setup native) :
    Ranked (roster native) := by
  intro index handle found
  simp only [roster, List.getElem?_map, Option.map_eq_some_iff] at found
  obtain ⟨owner, present, rfl⟩ := found
  exact aligned.1.2 index owner present

section Record
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel (State Spec Trace)
variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)

/-- Owner/KEM alignment of the native state maintained by a trace and of every test snapshot in it. -/
def TraceAligned (trace : Trace (n := n) configuration created credential) : Prop :=
  Aligned setup (nativeOf (n := n) configuration created credential trace) ∧
    ∀ snapshot ∈ trace.2, Aligned setup (RegistrationNativePlatformPublicAdapterLiveFsWitness.native configuration created credential snapshot)

/-- Each actual lower source callback of the instrumented trace keeps trace alignment and the read history: a test snapshot records the aligned pre-send state and the read history only advances its clock. -/
theorem trace_step (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : Trace (n := n) configuration created credential)
    (prior : TraceAligned configuration created credential before)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × Trace (n := n) configuration created credential)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep configuration created credential
      correct scope query).run before)) :
    TraceAligned configuration created credential result.2 ∧
      (RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration created credential result.2).observations =
        (RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration created credential before).observations := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨high, ⟨actual, called, rfl⟩, rfl⟩ := supported
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · exact RegistrationNativePlatformPublicAdapterLiveFsStopAligned.joint configuration created credential correct query before.1.1 actual.2 actual.1
      prior.1 (by simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.baseHandler, StateT.run] using called)
  · intro snapshot present
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note] at present
    split at present
    · exact prior.2 snapshot present
    · split at present
      · rcases List.mem_append.mp present with old | fresh
        · exact prior.2 snapshot old
        · rw [List.mem_singleton] at fresh
          subst fresh
          exact prior.1
      · exact prior.2 snapshot present

/-- The law invariant of the record model: the ledger projection is consistent and the trace is aligned. -/
def Inv (state : State (n := n) configuration created credential) : Prop :=
  RegistrationNativeLedger.Consistent state.1 ∧ TraceAligned configuration created credential state.2

/-- Every actual lower-query public callback of the record model keeps the law invariant, extends the ledger transcript and keeps the read history. -/
theorem record_step (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode).Domain) (before : State (n := n) configuration created credential)
    (prior : Inv configuration created credential before)
    (result : (Spec (source := source) (KemSK := KemSK) mode).Range (.inl query) × State (n := n) configuration created credential)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration created credential
      correct serverKid bounds mode (.inl query)).run before)) :
    Inv configuration created credential result.2 ∧ Grows configuration created credential before result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler, QueryImpl.flattenStateT,
    QueryImpl.mapStateTBase, StateT.run, StateT.mk, support_map, Set.mem_image] at supported
  obtain ⟨⟨⟨reply, ledger⟩, trace⟩, reached, rfl⟩ := supported
  have traced := PqxdhRecordLiftFlat.support_keep_oracle _
    (fun current : Trace (n := n) configuration created credential => TraceAligned configuration created credential current ∧
      (RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration created credential current).observations =
        (RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration created credential before.2).observations)
    (fun low current held next called => by
      obtain ⟨aligned, kept⟩ := trace_step configuration created credential correct _ low current held.1 next called
      exact ⟨aligned, kept.trans held.2⟩)
    _ before.2 ⟨prior.2, rfl⟩ _ reached
  have ledgerReached : (reply, ledger) ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler
      setup.source.crypto (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire
        RegistrationNativeConcreteCodec.wire)) serverKid bounds mode query).run before.1) := by
    apply OracleComp.support_simulateQ_run'_subset (n := ProbComp)
    rw [StateT.run'_eq, support_map]
    exact ⟨_, reached, rfl⟩
  obtain ⟨kept, grows⟩ := original_ledger _ _ serverKid bounds mode query before.1 prior.1 _ ledgerReached
  exact ⟨⟨kept, traced.1⟩, grows, traced.2⟩

/-- Every live read of the record model keeps the law invariant. -/
theorem read_step (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : State (n := n) configuration created credential)
    (prior : Inv configuration created credential before)
    (result : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × State (n := n) configuration created credential)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration created credential
      correct serverKid bounds mode (.inr request)).run before)) :
    Inv configuration created credential result.2 := by
  obtain ⟨_, ledger, native, snapshots, _⟩ :=
    read_support configuration created credential correct serverKid bounds mode request before result supported
  refine ⟨by rw [ledger]; exact prior.1, by rw [native]; exact prior.2.1, ?_⟩
  rw [snapshots]
  exact prior.2.2

/-- The per-query laws of the actual record handler, with the invariant `Inv`. -/
def laws (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode) :
    Laws (n := n) configuration created credential correct serverKid bounds mode where
  Inv := Inv configuration created credential
  roster_inv := fun _ held => ⟨ranked_of_aligned setup _ held.2.1, fun snapshot present => ranked_of_aligned setup _ (held.2.2 snapshot present)⟩
  step := fun query before held result reached => record_step configuration created credential correct serverKid bounds mode query before held
    result reached
  read_step := fun request before held result reached => read_step configuration created credential correct serverKid bounds mode request before
    held result reached

/-! ### Startup and the stopped share -/

section Profile
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp (Spec (source := source) (KemSK := KemSK) .P) Value)
variable {budget : Budget} (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (previous : P)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
include objects ensureInit serverEd in
private theorem roster_start (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    RegistrationNativeKemRosterAlignment.Holds ready.initial.state := by
  have erased : packet.val ∈ support (Subtype.val <$>
      RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n) setup configuration.generator configuration.view
        previous identityIndex identifier rng) := by
    rw [RegistrationNativePlatformPublicAdapterInitializationPhysical.source_erasure]
    exact packet.property
  rw [support_map] at erased
  obtain ⟨attached, sampled, same⟩ := erased
  have identical : attached = packet := Subtype.ext same
  rw [identical] at sampled
  have native : some ready.initial ∈ support ((fun packet => AdapterServerConstructorRunner.nativeView packet.val.1) <$>
      RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n) setup configuration.generator configuration.view
        previous identityIndex identifier rng) := by
    rw [support_map]
    refine ⟨packet, sampled, ?_⟩
    simp only [AdapterServerConstructorRunner.nativeView, returned, Option.map_some]
  rw [RegistrationNativePlatformPublicAdapterInitializationPhysical.native setup configuration.generator configuration.view
    configuration.views objects ensureInit serverEd configuration.mlGeneration configuration.edGetter configuration.mlGetter
    previous identityIndex identifier rng] at native
  exact RegistrationNativeKemRosterAlignmentRun.start_holds setup source ensureInit identityIndex identifier ready.initial native

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The initialized record state satisfies the law invariant: the empty ledger is consistent, the startup native state is aligned (actual generated startup, no initial-state premise) and there is no test snapshot. -/
theorem initial_inv (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    Inv configuration ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd identityIndex
        identifier rng previous packet ready returned) := by
  refine ⟨rfl, ?_, ?_⟩
  · change Aligned setup ready.initial.state
    exact ⟨roster_start configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned,
      RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersStartup.initialized configuration objects ensureInit serverEd
        identityIndex identifier rng previous packet ready returned⟩
  · intro snapshot present
    simp [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial] at present

/-- Stop normalisation of the live forward-secrecy record share: for every session coordinate `σ` and both events, the share of `σ` on the actual initialized record execution and the stopped share of `σ` have the same probability. -/
theorem stopped_share (σ : Session budget) (winning : Bool) :
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareGame (n := n) configuration correct objects ensureInit serverEd identityIndex
        identifier rng bounds adversary budget filter guess previous σ winning] {true} =
      𝒟[stoppedShare (n := n) configuration correct objects ensureInit serverEd identityIndex identifier rng bounds adversary filter guess
        previous σ winning] {true} :=
  stopped_share_of_laws configuration correct objects ensureInit serverEd identityIndex identifier rng bounds adversary filter guess previous
    (fun created credential serverKid => laws configuration created credential correct serverKid bounds .P)
    (fun packet ready returned => initial_inv configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)
    σ winning

end Profile

end Record

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.ledger_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.ledger_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.original_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.original_ledger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.TraceAligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.TraceAligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.trace_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.trace_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.Inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.Inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.record_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.record_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.read_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.read_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.laws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.initial_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.initial_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.stopped_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.stopped_share
