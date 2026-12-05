-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthentication
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationStages
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget
/-! A run invariant of the root/test-instrumented ordinary record model (S3b of the live forward-secrecy non-vacuity controls). The private Build capture table records, for every Build opening, the Build's session handle together with the authentication receipt that the source token chronology held for that handle at the opening. This module shows that a capture with an authentication receipt always names a session handle below the length of the native Server session table, both in the current state and in the state saved at every tested-send snapshot.

The reason is simple. At a Build opening the token chronology holds a receipt only for handles below the current session-table length (the existing coverage invariant `TokenChronologyCoverage.Covered.bounded`, maintained by the existing exact-authentication invariant). Later callbacks never shrink the session table (`TokenChronologyNative.logged_step`, field `length_le`) and never change an earlier capture (`BuildAuthentication.step_retained` via `RootBuildAuthenticationStages.source_callback`). The statement holds for every configuration, every adaptive record-model adversary and every mode; it makes no probability, freshness or secrecy claim. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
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
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)

open RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel (State Spec)
local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.State (n := n) configuration created credential
local notation "Exact" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationOrigins.Invariant configuration created credential
local notation "buildScan" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan

/-- Every private Build capture that carries an authentication receipt names a session handle below the length of the current native Server session table. -/
noncomputable def Bound (current : Joint) : Prop :=
  ∀ ordinal captured, (buildScan current.1.2).builds ordinal = some captured → captured.authentication.isSome →
    captured.session < (current.1.1.1.1.1).server.sessions.length

/-- The exact-authentication invariant together with the capture bound. -/
noncomputable def Maintained (current : Joint) : Prop := Exact current ∧ Bound configuration created credential current

/-- The maintained pair now and at every tested-send snapshot of a root/test trace. -/
noncomputable def TraceMaintained (current : Trace) : Prop :=
  Maintained configuration created credential current.1.1 ∧
    ∀ snapshot ∈ current.2, Maintained configuration created credential snapshot.before

/-- The maintained pair for a record-model state. -/
noncomputable def Invariant (current : State (n := n) configuration created credential) : Prop :=
  TraceMaintained configuration created credential current.2

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)

/-- One actual joint source callback keeps the capture bound: a new Build capture is bounded by the token coverage at its opening, and the session table never shrinks. -/
theorem bound_query (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before after : Joint)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (exact : Exact before) (prior : Bound configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before)) :
    Bound configuration created credential after := by
  have paired := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support configuration created credential correct
    query before after reply supported
  have grown := (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.logged_step configuration created credential
    query before.1 after.1 reply paired.1).length_le
  have sourced := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source configuration created credential
    query before.1 after.1 reply paired.1
  have folded := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationStages.source_callback configuration created query
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before.1)
    (.ok (reply, RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1)),
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1).backend)
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.empty sourced
  change buildScan after.1.2 =
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.step _
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.step _ (buildScan before.1.2)) at folded
  have covered : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.Covered
      (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.scan before.1.2
        RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty)
      (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.table before.1.1.1) := exact.1.1.1.2
  intro ordinal captured found present
  rw [folded, RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.close_builds] at found
  have old : (buildScan before.1.2).builds ordinal = some captured →
      captured.session < (after.1.1.1.1.1).server.sessions.length :=
    fun earlier => lt_of_lt_of_le (prior ordinal captured earlier present) grown
  rcases query with ((coin | command) | refused)
  · exact old found
  · cases command with
    | build handle application =>
      rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.opened_build] at found
      dsimp only at found
      by_cases fresh : ordinal = (buildScan before.1.2).authentication.position + 1
      · subst fresh
        rw [Function.update_self] at found
        cases found
        obtain ⟨receipt, recorded⟩ := Option.isSome_iff_exists.mp present
        change (buildScan before.1.2).authentication.tokens handle = some receipt at recorded
        rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan_authentication] at recorded
        exact lt_of_lt_of_le (covered.bounded handle receipt recorded) grown
      · rw [Function.update_of_ne fresh] at found
        exact old found
    | _ => exact old found
  · exact old found

/-- One actual joint source callback keeps the maintained pair. -/
theorem maintained_query (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before after : Joint)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (prior : Maintained configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before)) :
    Maintained configuration created credential after :=
  ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationOrigins.query configuration created credential correct
      query before after reply prior.1 supported,
    bound_query configuration created credential correct query before after reply prior.1 prior.2 supported⟩

private theorem old_step (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query ×
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential)
    (prior : Maintained configuration created credential before.1)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep
      configuration created credential correct query).run before)) : Maintained configuration created credential result.2.1 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep, StateT.run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  exact maintained_query configuration created credential correct query before.1 actual.2 actual.1 prior called

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem noted (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : Trace)
    (prior : TraceMaintained configuration created credential before) :
    ∀ snapshot ∈ RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note
      configuration created credential currentScope query before.1 before.2, Maintained configuration created credential snapshot.before := by
  cases currentScope with
  | none => exact prior.2
  | some currentScope =>
    by_cases sending : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.isSend query = true
    · simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note, sending, ite_true, List.mem_append,
        List.mem_singleton]
      intro snapshot found
      rcases found with old | same
      · exact prior.2 snapshot old
      · cases same
        exact prior.1
    · simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note, sending,
        Bool.false_eq_true, ite_false] using prior.2

private theorem source_step (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : Trace)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × Trace)
    (prior : TraceMaintained configuration created credential before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep
      configuration created credential correct currentScope query).run before)) : TraceMaintained configuration created credential result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep, StateT.run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  exact ⟨old_step configuration created credential correct query before.1 actual prior.1 called,
    noted configuration created credential currentScope query before prior⟩

private theorem lower (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A) (before : Trace) (result : A × Trace)
    (prior : TraceMaintained configuration created credential before)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep
      configuration created credential correct currentScope) work).run before)) : TraceMaintained configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (TraceMaintained configuration created credential)
    (fun query current held actual called => source_step configuration created credential correct currentScope query current actual held called)
    work before prior result supported

/-- Every record-model query keeps the maintained pair now and at every tested-send snapshot. -/
theorem query (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (selected : (Spec (source := source) (KemSK := KemSK) mode).Domain)
    (before : State (n := n) configuration created credential)
    (result : (Spec (source := source) (KemSK := KemSK) mode).Range selected × State (n := n) configuration created credential)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
      configuration created credential correct serverKid bounds mode selected).run before)) : Invariant configuration created credential result.2 := by
  cases selected with
  | inl selected =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler,
      QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run, StateT.mk, support_map] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    exact lower configuration created credential correct _ _ before.2 actual prior called
  | inr request =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.read,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.delegate,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.readOperation,
      StateT.run, map_pure, mem_support_pure_iff] at supported
    cases supported
    exact prior

/-- Every adaptive record-model program keeps the maintained pair now and at every tested-send snapshot. -/
theorem program (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (before : State (n := n) configuration created credential) (result : A × State (n := n) configuration created credential)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
      configuration created credential correct serverKid bounds mode) work).run before)) : Invariant configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (Invariant configuration created credential)
    (fun selected current proof actual called => query configuration created credential correct serverKid bounds mode selected current actual proof called)
    work before prior result supported

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- From the literal cold constructor, every supported record-model run ends with the maintained pair now and at every tested-send snapshot. -/
theorem initialized (previous : P)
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
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned))) :
    Invariant configuration ready.initial.created ready.initial.credential result.2 := by
  apply program configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds mode work _ result _ supported
  refine ⟨⟨⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOriginsExecution.cold
    configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned, ?_⟩, ?_⟩, ?_⟩
  · intro identifier origin selected
    change none = some origin at selected
    cases selected
  · intro ordinal captured found
    change none = some captured at found
    cases found
  · intro snapshot present; cases present

/-- At every tested-send snapshot of a supported record-model run from the cold constructor, every private Build capture with an authentication receipt names a session handle below the length of the native Server session table of the snapshot (`LiveFsWitness.native`). -/
theorem snapshot_bound (previous : P)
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
    (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) configuration
      ready.initial.created ready.initial.credential) (recorded : snapshot ∈ result.2.2.2)
    (ordinal : Nat) (captured : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.Captured)
    (found : (buildScan snapshot.before.1.2).builds ordinal = some captured) (present : captured.authentication.isSome) :
    captured.session < (RegistrationNativePlatformPublicAdapterLiveFsWitness.native configuration ready.initial.created
      ready.initial.credential snapshot).server.sessions.length :=
  ((initialized configuration correct objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds mode
    work result supported).2 snapshot recorded).2 ordinal captured found present

/-- The tested Server-peer session at a snapshot. At every tested-send snapshot of a supported record-model run from the cold constructor whose handle is a Server peer with a live source kernel, the private Build capture of the selected birth carries the original authentication receipt; if the native Server session table of the snapshot has at most one slot, the captured session handle is 0, so the witness reads session 0 (`LiveFsWitness.testedSession`) for every public transcript. -/
theorem peer_session (previous : P)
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
    (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) configuration
      ready.initial.created ready.initial.credential) (recorded : snapshot ∈ result.2.2.2)
    (peer : U64) (route : snapshot.scope.handle = .peer peer) (current : ratchet.concrete.ConcreteRatchetKernel)
    (present : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.kernel configuration ready.initial.created
      ready.initial.credential snapshot = some current)
    (single : (RegistrationNativePlatformPublicAdapterLiveFsWitness.native configuration ready.initial.created
      ready.initial.credential snapshot).server.sessions.length ≤ 1) :
    ∃ origin original,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected configuration ready.initial.created
        ready.initial.credential snapshot = some (origin, current) ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget.entry configuration ready.initial.created
        ready.initial.credential snapshot = some ⟨0, some original.registration, some original⟩ ∧
      ∀ transcript, RegistrationNativePlatformPublicAdapterLiveFsWitness.testedSession configuration ready.initial.created
        ready.initial.credential transcript snapshot = some 0 := by
  have exact := (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthentication.initialized configuration correct
    objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds mode work result supported).2
      snapshot recorded
  obtain ⟨origin, handle, original, _initial, _hashed, chosen, _authentication, capturedAt, _rest⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget.lookup configuration ready.initial.created
      ready.initial.credential snapshot exact peer route current present
  have found : (buildScan snapshot.before.1.2).builds origin.callback = some ⟨handle, some original.registration, some original⟩ := by
    simpa [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget.entry, route, chosen] using capturedAt
  have below := snapshot_bound configuration correct objects ensureInit serverEd identityIndex identifier rng previous packet ready
    returned bounds mode work result supported snapshot recorded origin.callback _ found rfl
  have zero : handle = 0 := by
    change handle < _ at below
    omega
  subst zero
  refine ⟨origin, original, chosen, capturedAt, fun transcript => ?_⟩
  simp [RegistrationNativePlatformPublicAdapterLiveFsWitness.testedSession, route, capturedAt]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.bound_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.bound_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.maintained_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.maintained_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.initialized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.snapshot_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.snapshot_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.peer_session' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.peer_session

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.Bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.Bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.Maintained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.Maintained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.TraceMaintained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.TraceMaintained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.Invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.Invariant
