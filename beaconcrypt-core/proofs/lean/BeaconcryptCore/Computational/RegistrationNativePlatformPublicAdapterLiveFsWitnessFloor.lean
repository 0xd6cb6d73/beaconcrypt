-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorExecution
/-! Server-to-Beacon floor of the live forward-secrecy witness on the ordinary record profile. The existing birth-floor invariant (`LiveDisclosureBirthFloorRegistration.Invariant`: every native Server peer kernel has a send counter of at least one, because registration consumed sequence one) was proved for the initial-ledger challenge execution. This module carries it through the root/test-instrumented ordinary record model (`LiveDisclosureRootRecordModel`), for the current source state and for the pre-send source state kept in every test snapshot, from the literal cold constructor. Each lower callback is the original logged dispatcher callback (`LiveDisclosureRootJoint.query_base`), whose preservation is `LiveDisclosureBirthFloorRegistration.query`; live reads change no source state. Consequently a Server-to-Beacon witness has depth at least one, and a non-exhausted tested Server send uses wire sequence at least two. These are operational facts of the source, not cryptographic bounds. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitnessFloor
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhDeploymentInterface (Budget Handle)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Witness Direction)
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
open RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration (Invariant)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History)
local notation "TraceState" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.State (n := n) configuration created credential

/-- The Server birth floor on the current source state of a record trace and on the pre-send source state of every test snapshot. -/
def TraceFloor (current : TraceState) : Prop :=
  Invariant configuration created credential current.1.1.1 ∧
    ∀ snapshot ∈ current.2, Invariant configuration created credential snapshot.before.1

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)

private theorem source_step (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : TraceState)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × TraceState)
    (prior : TraceFloor configuration created credential before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep
      configuration created credential correct currentScope query).run before)) :
    TraceFloor configuration created credential result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep, StateT.run, Functor.map_map, support_map,
    Set.mem_image] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  have logged : (actual.1, actual.2.1) ∈ support ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler
      configuration created credential query).run before.1.1.1) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_base configuration created credential correct query before.1.1,
      support_map]
    exact ⟨actual, called, rfl⟩
  refine ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration.query configuration created credential query
    before.1.1.1 actual.2.1 actual.1 prior.1 logged, ?_⟩
  intro snapshot present
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note] at present
  split at present
  · exact prior.2 snapshot present
  · split at present
    · rcases List.mem_append.mp present with old | added
      · exact prior.2 snapshot old
      · rw [List.mem_singleton.mp added]
        exact prior.1
    · exact prior.2 snapshot present

private theorem lower (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A) (before : TraceState) (result : A × TraceState)
    (prior : TraceFloor configuration created credential before)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep
      configuration created credential correct currentScope) work).run before)) :
    TraceFloor configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (TraceFloor configuration created credential)
    (fun query current proof actual called => source_step configuration created credential correct currentScope query current actual proof called)
    work before prior result supported

/-- Every original record/test/fresh/read query of the root/test-instrumented record model preserves the Server birth floor on the current source state and on every test snapshot. -/
theorem query (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (selected : (Spec (source := source) (KemSK := KemSK) mode).Domain)
    (before : State (n := n) configuration created credential)
    (result : (Spec (source := source) (KemSK := KemSK) mode).Range selected × State (n := n) configuration created credential)
    (prior : TraceFloor configuration created credential before.2)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
      configuration created credential correct serverKid bounds mode selected).run before)) :
    TraceFloor configuration created credential result.2.2 := by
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

/-- Every adaptive record-model client preserves the floor invariant. -/
theorem program (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (before : State (n := n) configuration created credential) (result : A × State (n := n) configuration created credential)
    (prior : TraceFloor configuration created credential before.2)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
      configuration created credential correct serverKid bounds mode) work).run before)) :
    TraceFloor configuration created credential result.2.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (fun current : State (n := n) configuration created credential =>
      TraceFloor configuration created credential current.2)
    (fun selected current proof actual called => query configuration created credential correct serverKid bounds mode selected current actual proof called)
    work before prior result supported

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- The literal cold constructor establishes the floor invariant for the whole ordinary record execution. -/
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
    TraceFloor configuration ready.initial.created ready.initial.credential result.2.2 := by
  apply program configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds mode work _ result _ supported
  refine ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorExecution.cold
    configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned, ?_⟩
  intro snapshot present
  cases present

/-- Server-to-Beacon floor of the live witness on the ordinary record profile. On every supported initialized record run, a witness whose direction is Server-to-Beacon has depth at least one: the tested Server peer kernel already consumed registration sequence one. If that kernel's send counter is not exhausted, its tested send begins at wire sequence at least two. -/
theorem serverToBeacon_floor (previous : P)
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
    (budget : Budget) (h : History source KemSK) (w : Witness budget)
    (found : RegistrationNativePlatformPublicAdapterLiveFsWitness.witness configuration ready.initial.created ready.initial.credential budget
      (result.1, result.2.1) result.2.2 h = some w)
    (direction : w.target.direction = .serverToBeacon) :
    1 ≤ w.target.depth.val ∧ ∃ snapshot origin current, result.2.2.2.head? = some snapshot ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected configuration ready.initial.created ready.initial.credential
        snapshot = some (origin, current) ∧
      w.target.depth.val = current.refined.control.send_sequence.val ∧
      ∀ context : RawCtxSourceSend.SealContext, current.refined.control.send_sequence ≠ core.num.U64.MAX →
        ∃ pending, RawCtxSourceSend.beginSend current context = .SendKdfRequested pending ∧ 2 ≤ pending.sequence.val := by
  obtain ⟨snapshot, origin, current, linked, head, chosen, _, _, _, directed, depth, _, _, _, _⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsWitness.witness_spec configuration ready.initial.created ready.initial.credential budget
      (result.1, result.2.1) result.2.2 h w found
  have recorded : snapshot ∈ result.2.2.2 := by
    obtain ⟨rest, split⟩ := List.head?_eq_some_iff.mp head
    rw [split]
    exact List.mem_cons_self
  have floor := (initialized configuration correct objects ensureInit serverEd identityIndex identifier rng previous packet ready returned
    bounds mode work result supported).2 snapshot recorded
  have present := RegistrationNativePlatformPublicAdapterLiveFsWitness.selected_kernel configuration ready.initial.created
    ready.initial.credential snapshot origin current chosen
  have counted : 1 ≤ current.refined.control.send_sequence.val := by
    cases route : snapshot.scope.handle with
    | owner index =>
      rw [route] at directed
      rw [direction] at directed
      cases directed
    | peer keyId =>
      have bounded := RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorCarrier.source_floor setup configuration.view
        configuration.views ready.initial.created ready.initial.credential snapshot.before.1.1.1.1 snapshot.before.1.1.2.base 1 floor
      apply bounded keyId current
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.kernel,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner, route] at present
      exact present
  refine ⟨depth ▸ counted, snapshot, origin, current, head, chosen, depth, ?_⟩
  intro context active
  obtain ⟨pending, began, _, _, _, _, _, advanced, _, _⟩ := RawCtxSourceSend.beginSend_fields current context active
  exact ⟨pending, began, by omega⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitnessFloor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitnessFloor.TraceFloor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitnessFloor.TraceFloor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitnessFloor.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitnessFloor.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitnessFloor.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitnessFloor.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitnessFloor.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitnessFloor.initialized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitnessFloor.serverToBeacon_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitnessFloor.serverToBeacon_floor
