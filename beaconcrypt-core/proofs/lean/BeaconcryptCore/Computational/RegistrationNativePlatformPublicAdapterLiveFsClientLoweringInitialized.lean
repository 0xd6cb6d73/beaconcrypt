-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering
/-! The actual initialized stopped program is the concrete private ledger client without any caller initialization, refusal or run equation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering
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





variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)


open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize (normalizeSide)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger (clientLedger)
open RegistrationNativePlatformPublicAdapterLiveFsClientStopRule (clientStop)

/-- The actual initialized stopped program moves into its executable client; all invariants and selected-address exclusions are derived internally. -/
theorem stopped_moves {Value : Type} (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) (returned : packet.val.1.ready = some ready)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P) Value) :
    (fun result => ((result.1, view configuration ready.initial.created ready.initial.credential result.2),
      normalizeSide (sideOf configuration ready.initial.created ready.initial.credential result.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped configuration ready.initial.created
        ready.initial.credential correct target ready.initial.public.serverKeyId bounds .P) work).run
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
          identityIndex identifier rng previous packet ready returned, false) =
    Prod.map id normalizeSide <$>
      (simulateQ (side setup checks (RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation configuration
        ready.initial.created ready.initial.credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)))
        ((simulateQ (clientLedger setup.source.crypto ready.initial.created ready.initial.credential
          (clientStop ready.initial.created ready.initial.credential target) (some target.2.val) ready.initial.public.serverKeyId bounds) work).run
          ClientState.initial)).run
        (sideOf configuration ready.initial.created ready.initial.credential
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
            identityIndex identifier rng previous packet ready returned, false)) := by
  have initialized := initial_inv configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned
  rw [RegistrationNativePlatformPublicAdapterLiveFsClientStop.stopped_filtered configuration ready.initial.created ready.initial.credential
    correct target ready.initial.public.serverKeyId bounds work _ initialized.1]
  have moved := moves_in configuration ready.initial.created ready.initial.credential correct
    (clientStop ready.initial.created ready.initial.credential target) (some target.2.val) ready.initial.public.serverKeyId bounds
    (refused_unreached configuration ready.initial.created ready.initial.credential target) work _ initialized
  simpa only [initial_view configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned] using moved

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.stopped_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.stopped_moves

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.stopped_moves includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.moves_in, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.initial_inv, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.refused_unreached,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStop.stopped_filtered]
