-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringNormalized
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRefusalSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadClientSource
/-! Actual stopped live reads have the same optional replies, history, flag and normalized backend in the executable private ledger client. -/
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


open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead (clientRead)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize (normalizeSide projectedSide)

/-- The actual filtered read equals the private read client, with all refusals and absent replies preserved. -/
theorem read_normalized (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (unreached : Unreached configuration created credential policy refused)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : Record × Bool) (held : Inv configuration created credential before) :
    (simulateQ (projectedSide configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
      ((clientRead created credential policy refused request).run (view configuration created credential before))).run
        (normalizeSide (sideOf configuration created credential before)) =
      (fun result => ((result.1, view configuration created credential result.2),
        normalizeSide (sideOf configuration created credential result.2))) <$>
      (filtered configuration created credential correct policy serverKid bounds (.inr request)).run before := by
  have permitted := congrArg (Functor.map (Prod.map id normalizeSide))
    (read_refusal configuration created credential policy refused unreached before held request)
  rw [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.side_program,
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.side_program] at permitted
  rw [permitted]
  have answered := RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.client_projected_source_none
    configuration created credential policy request (view configuration created credential before)
    before.1.2.1.1.1.1.1.1 before.1.2.1.1.2.1 before.1.2.1.1.2.2
  simp only [sideOf, RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState] at answered ⊢
  rw [answered]
  simp only [filtered, RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.read,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.delegate,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.readOperation, StateT.run, map_pure]
  simp only [view, RegistrationNativePlatformPublicAdapterLiveFsStopHandler.nativeOf]
  by_cases stopped : policy before.1.1.ledger.transcript
    (RegistrationNativeKemServerState.project
      (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.nativeOf configuration created credential before.1.2)) request = true
  · simp only [RegistrationNativePlatformPublicAdapterLiveFsStopHandler.nativeOf] at stopped
    simp only [stopped, ite_true, map_pure]
  · simp only [RegistrationNativePlatformPublicAdapterLiveFsStopHandler.nativeOf] at stopped
    simp only [stopped]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.read_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.read_normalized

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.read_normalized includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.read_refusal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.client_projected_source_none,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.side_program]
