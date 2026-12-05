-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTapeExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationOrigins
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity
/-! The original complete mode O/P record/read profile preserves exact Beacon Finish/first-record/pinned-ML authentication occurrence association at every current and historical tested send. This strengthens root-byte provenance with actual source occurrence lookup, without changing any public test gate, observation or shared hidden bit. The invariant is derived internally from the same actual cold constructor. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordBeaconAuthentication
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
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
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.State (n := n) configuration created credential
local notation "Exact" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationOrigins.Invariant configuration created credential

noncomputable def TraceInvariant (before : Trace) : Prop :=
  Exact before.1.1 ∧ ∀ snapshot ∈ before.2, Exact snapshot.before
noncomputable def Invariant (before : State (n := n) configuration created credential) : Prop :=
  TraceInvariant configuration created credential before.2

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)

private theorem old_step (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential)
    (prior : Exact before.1)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep
      configuration created credential correct query).run before)) : Exact result.2.1 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep, StateT.run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationOrigins.query configuration created credential correct
    query before.1 actual.2 actual.1 prior called

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem noted (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : Trace)
    (prior : TraceInvariant configuration created credential before) :
    ∀ snapshot ∈ RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note
      configuration created credential currentScope query before.1 before.2, Exact snapshot.before := by
  cases currentScope with
  | none => exact prior.2
  | some currentScope =>
    by_cases sending : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.isSend query = true
    · simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note, sending, ite_true, List.mem_append, List.mem_singleton]
      intro snapshot found
      rcases found with old | same
      · exact prior.2 snapshot old
      · cases same
        exact prior.1
    · simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note, sending,
        Bool.false_eq_true, ite_false] using prior.2

/-- Each actual lower callback retains exact original Beacon ML authentication occurrences, both now and at every previous tested-send snapshot. -/
theorem source_step (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : Trace)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × Trace)
    (prior : TraceInvariant configuration created credential before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep
      configuration created credential correct currentScope query).run before)) : TraceInvariant configuration created credential result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep, StateT.run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  exact ⟨old_step configuration created credential correct query before.1 actual prior.1 called,
    noted configuration created credential currentScope query before prior⟩

private theorem lower (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A) (before : Trace) (result : A × Trace)
    (prior : TraceInvariant configuration created credential before)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep
      configuration created credential correct currentScope) work).run before)) : TraceInvariant configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (TraceInvariant configuration created credential)
    (fun query current held actual called => source_step configuration created credential correct currentScope query current actual held called)
    work before prior result supported

/-- Every unchanged original record/test/fresh/read query retains its actual earlier Finish authentication, including original visible Finish bytes and every admitted/rejected test. -/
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

/-- All repeated shared-bit tests preserve their own exact source authentication cut through the whole actual original-mode schedule. -/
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

/-- Exact Beacon ML authentication occurrences and every historical tested send are initialized from the literal actual constructor; there is no caller starting invariant or source-run equation. -/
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
  refine ⟨⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOriginsExecution.cold
    configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned, ?_⟩, ?_⟩
  · intro identifier origin selected
    change none = some origin at selected
    cases selected
  · intro snapshot present; cases present

/-- Exact ordinary source authentication occurrences and every test snapshot are retained in the same full initialized public-receipt execution. -/
theorem initialized_tape (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (result : A × RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.State (n := n) configuration ready.initial.created ready.initial.credential mode)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.handler configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds mode) work).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned, []))) :
    Invariant configuration ready.initial.created ready.initial.credential result.2.1 :=
  initialized configuration correct objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds mode work
    (result.1, result.2.1)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTapeExecution.model_support configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds mode work
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial
          configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned, []) result supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordBeaconAuthentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordBeaconAuthentication.source_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordBeaconAuthentication.source_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordBeaconAuthentication.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordBeaconAuthentication.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordBeaconAuthentication.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordBeaconAuthentication.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordBeaconAuthentication.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordBeaconAuthentication.initialized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordBeaconAuthentication.initialized_tape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordBeaconAuthentication.initialized_tape
