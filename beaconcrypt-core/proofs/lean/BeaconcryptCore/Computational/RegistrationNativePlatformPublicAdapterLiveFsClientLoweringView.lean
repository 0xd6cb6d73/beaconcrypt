-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitness
/-! The exact source record state projects to private client metadata and the original root-aware backend. A policy-filtered source handler makes stopped reads explicit without changing their other semantics. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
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

noncomputable def view (before : Record × Bool) : ClientState n source KemSK :=
  ⟨before.1.1,
    RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.rootsOf configuration created credential before.1.2.1.1,
    before.1.2.2.map (viewSnapshot configuration created credential),
    RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration created credential before.1.2,
    before.2⟩

noncomputable def sideOf (before : Record × Bool) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before.1.2.1.1

noncomputable def filtered (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    QueryImpl (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P)
      (StateT (Record × Bool) ProbComp)
  | .inl query => fun before => (fun result => (result.1, result.2, before.2)) <$>
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
        configuration created credential correct serverKid bounds .P (.inl query)).run before.1
  | .inr request => fun before =>
      if policy before.1.1.ledger.transcript
        (RegistrationNativeKemServerState.project
          (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.nativeOf configuration created credential before.1.2)) request then
        pure (none, before.1, true)
      else (fun result => (result.1, result.2, before.2)) <$>
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
          configuration created credential correct serverKid bounds .P (.inr request)).run before.1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.sideOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.sideOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.filtered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.filtered
