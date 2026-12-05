-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRecord
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringHistorySource
/-! The stopped ledger lowering maintains its actual roster and history-count invariants. -/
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




/-- The concrete roster/ledger and exact read-count facts needed for source/client coupling. -/
def Inv (before : Record × Bool) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveFsStopLaws.Inv configuration created credential before.1 ∧
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringHistory.Counted configuration created credential before.1.2

/-- Every policy-filtered actual callback preserves the concrete coupling facts, including stopped reads. -/
theorem inv_step (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (before : Record × Bool) (held : Inv configuration created credential before)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Range query × (Record × Bool))
    (supported : result ∈ support ((filtered configuration created credential correct policy serverKid bounds query).run before)) :
    Inv configuration created credential result.2 := by
  cases query with
  | inl query =>
    simp only [filtered, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨actual, called, rfl⟩ := supported
    exact ⟨(RegistrationNativePlatformPublicAdapterLiveFsStopLaws.record_step configuration created credential correct
      serverKid bounds .P query before.1 held.1 actual called).1,
      RegistrationNativePlatformPublicAdapterLiveFsClientLoweringHistory.record_step configuration created credential correct
        serverKid bounds .P query before.1 held.2 actual called⟩
  | inr request =>
    simp only [filtered, StateT.run] at supported
    split at supported
    · simp only [support_pure, Set.mem_singleton_iff] at supported
      cases supported
      exact held
    · simp only [support_map, Set.mem_image] at supported
      obtain ⟨actual, called, rfl⟩ := supported
      exact ⟨RegistrationNativePlatformPublicAdapterLiveFsStopLaws.read_step configuration created credential correct
        serverKid bounds .P request before.1 held.1 actual called,
        RegistrationNativePlatformPublicAdapterLiveFsClientLoweringHistory.read_step configuration created credential correct
          serverKid bounds .P request before.1 held.2 actual called⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.Inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.Inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.inv_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.inv_step

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.inv_step includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.record_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringHistory.record_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringHistory.read_step]
