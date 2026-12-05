-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessLink
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins
/-! Actual root-origin, snapshot and public-roster invariants survive the stopped record execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)

open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan empty Origin)
local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential

open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Snapshot)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget (recordOwner)

open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessView (viewSnapshot)

local notation "Record" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) configuration created credential
local notation "ModelSpec" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) PqxdhDeploymentInterface.Mode.P

noncomputable def Inv (before : Record) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins.Invariant configuration created credential before ∧
    RegistrationNativePlatformPublicAdapterLiveFsStopLaws.Inv configuration created credential before

/-- The real record handler maintains the exact source origins and aligned snapshot data required by the client witness. -/
theorem handler_step (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (query : (ModelSpec).Domain)
    (before : Record) (result : (ModelSpec).Range query × Record) (prior : Inv configuration created credential before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
      configuration created credential correct serverKid bounds .P query).run before)) :
    Inv configuration created credential result.2 := by
  refine ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins.query
    configuration created credential correct serverKid bounds .P query before result prior.1 supported, ?_⟩
  cases query with
  | inl query => exact (RegistrationNativePlatformPublicAdapterLiveFsStopLaws.record_step
      configuration created credential correct serverKid bounds .P query before prior.2 result supported).1
  | inr request =>
    exact RegistrationNativePlatformPublicAdapterLiveFsStopLaws.read_step
      configuration created credential correct serverKid bounds .P request before prior.2 result supported

/-- Refusing a flagged read preserves all source-origin and snapshot invariants; every other request follows the original actual handler. -/
theorem stopped_step (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    {budget : PqxdhDeploymentInterface.Budget} (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (query : (ModelSpec).Domain)
    (before : Record × Bool) (result : (ModelSpec).Range query × (Record × Bool))
    (prior : Inv configuration created credential before.1)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped
      configuration created credential correct target serverKid bounds .P query).run before)) :
    Inv configuration created credential result.2.1 := by
  cases query with
  | inl query =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped, StateT.run, support_map] at supported
    obtain ⟨actual, called, rfl⟩ := supported
    exact handler_step configuration created credential correct serverKid bounds (.inl query) before.1 actual prior called
  | inr request =>
    cases flagged : RegistrationNativePlatformPublicAdapterLiveFsStopHandler.triggered
      configuration created credential target before.1 request with
    | false =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped, flagged,
        Bool.false_eq_true, ite_false, StateT.run, support_map] at supported
      obtain ⟨actual, called, rfl⟩ := supported
      exact handler_step configuration created credential correct serverKid bounds (.inr request) before.1 actual prior called
    | true =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped, flagged,
        ite_true, StateT.run, mem_support_pure_iff] at supported
      cases supported
      exact prior

/-- Every adaptive stopped execution retains the full witness invariant, including after reads that are locally refused. -/
theorem program (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    {budget : PqxdhDeploymentInterface.Budget} (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) {Value : Type}
    (work : OracleComp (ModelSpec) Value) (before : Record × Bool) (result : Value × (Record × Bool))
    (prior : Inv configuration created credential before.1)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped
      configuration created credential correct target serverKid bounds .P) work).run before)) :
    Inv configuration created credential result.2.1 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (fun current => Inv configuration created credential current.1)
    (fun query current held actual called => stopped_step configuration created credential correct target
      serverKid bounds query current actual held called) work before prior result supported

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- The literal initialized source already has the origin and aligned snapshot invariants needed by the stopped client. -/
theorem initial_inv (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    Inv configuration ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
        identityIndex identifier rng previous packet ready returned) := by
  refine ⟨?_, RegistrationNativePlatformPublicAdapterLiveFsStopLaws.initial_inv
    configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned⟩
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins.initialized
    (configuration := configuration) (correct := correct) (objects := objects) (ensureInit := ensureInit)
    (serverEd := serverEd) (identityIndex := identityIndex) (identifier := identifier) (rng := rng)
    previous packet ready returned bounds .P (pure ())
      ((), RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
        identityIndex identifier rng previous packet ready returned) (by simp)

#guard_full_output_values handler_step includes [
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins.query,
  RegistrationNativePlatformPublicAdapterLiveFsStopLaws.record_step,
  RegistrationNativePlatformPublicAdapterLiveFsStopLaws.read_step]
#guard_full_output_values program includes [stopped_step, handler_step]
#guard_full_output_values initial_inv includes [
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins.initialized,
  RegistrationNativePlatformPublicAdapterLiveFsStopLaws.initial_inv]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped.Inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped.Inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped.handler_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped.handler_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped.stopped_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped.stopped_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped.initial_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped.initial_inv
