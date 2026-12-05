-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionRouting
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringInitialized
/-! The original initialized stopped FS decision is exactly the decision of the concrete routed private client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution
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

open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)
local notation "Record" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) configuration created credential

open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (afterLow)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide (newObs)
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Trace (n := n) configuration created credential


open RegistrationNativePlatformPublicAdapterLiveFsClientLowering (view)
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)


/-- The initialized stopped run has the exact actual template decision on the original root-aware backend. -/
theorem stopped_client (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) (returned : packet.val.1.ready = some ready)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) {Value : Type}
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P) Value) :
    (fun result => RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareDecision configuration budget filter guess target winning
      ready.initial.created ready.initial.credential ready.initial.public (result.1, result.2.1) && !result.2.2) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped configuration ready.initial.created
        ready.initial.credential correct target ready.initial.public.serverKeyId bounds .P) (adversary ready.initial.public)).run
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
          identityIndex identifier rng previous packet ready returned, false) =
    Prod.fst <$> (simulateQ (side setup checks (RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation configuration
      ready.initial.created ready.initial.credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)))
      (liveTemplate setup.source budget filter guess target winning ready.initial.created ready.initial.credential ready.initial.public bounds adversary)).run
      (RegistrationNativePlatformPublicAdapterLiveFsClientLowering.sideOf configuration ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
          identityIndex identifier rng previous packet ready returned, false)) := by
  have moved := RegistrationNativePlatformPublicAdapterLiveFsClientLowering.stopped_moves configuration objects ensureInit serverEd
    identityIndex identifier rng correct previous packet ready returned bounds budget target (adversary ready.initial.public)
  have mapped := congrArg (Functor.map (fun result => clientDecision setup.source budget filter guess target winning
    (result.1.1, result.1.2.ledger) result.1.2)) moved
  have events :
      (fun result => RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareDecision configuration budget filter guess target winning
        ready.initial.created ready.initial.credential ready.initial.public (result.1, result.2.1) && !result.2.2) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped configuration ready.initial.created
          ready.initial.credential correct target ready.initial.public.serverKeyId bounds .P) (adversary ready.initial.public)).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
            identityIndex identifier rng previous packet ready returned, false) =
      (fun result => clientDecision setup.source budget filter guess target winning (result.1, result.2.1.1)
        (view configuration ready.initial.created ready.initial.credential result.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped configuration ready.initial.created
          ready.initial.credential correct target ready.initial.public.serverKeyId bounds .P) (adversary ready.initial.public)).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
            identityIndex identifier rng previous packet ready returned, false) := by
    apply PqxdhDeploymentEnvironmentReal.map_congr_support
    intro result supported
    exact event_projection configuration objects ensureInit serverEd identityIndex identifier rng correct previous packet ready returned
      bounds budget target filter guess winning (adversary ready.initial.public) result supported
  rw [events]
  simpa only [liveTemplate, view, bind_pure_comp, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map_def, id_eq] using mapped

/-- The original initialized stopped decision is exactly the actual routed private-KEM client decision. -/
theorem stopped_real (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) (returned : packet.val.1.ready = some ready)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) {Value : Type}
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P) Value) :
    (fun result => RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareDecision configuration budget filter guess target winning
      ready.initial.created ready.initial.credential ready.initial.public (result.1, result.2.1) && !result.2.2) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped configuration ready.initial.created
        ready.initial.credential correct target ready.initial.public.serverKeyId bounds .P) (adversary ready.initial.public)).run
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
          identityIndex identifier rng previous packet ready returned, false) =
    liveReal configuration ready.initial.created ready.initial.credential budget filter guess target winning ready.initial.public bounds adversary
      (RegistrationNativePlatformPublicAdapterLiveFsClientLowering.sideOf configuration ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
          identityIndex identifier rng previous packet ready returned, false)).1 := by
  exact (stopped_client configuration objects ensureInit serverEd identityIndex identifier rng correct previous packet ready returned
    bounds budget target filter guess winning adversary).trans
    (template_real configuration ready.initial.created ready.initial.credential budget filter guess target winning ready.initial.public bounds adversary
      (RegistrationNativePlatformPublicAdapterLiveFsClientLowering.sideOf configuration ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
          identityIndex identifier rng previous packet ready returned, false)))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.stopped_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.stopped_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.stopped_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.stopped_real

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.stopped_client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.event_projection,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.stopped_moves]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.stopped_real includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.stopped_client, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.template_real]
