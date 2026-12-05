-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringView
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRuleSource
/-! The executable client policy is the original stopped-read rule on all actually aligned source states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStop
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


open RegistrationNativePlatformPublicAdapterLiveFsClientLowering (filtered)
open RegistrationNativePlatformPublicAdapterLiveFsClientStopRule (clientStop triggered_client)
local notation "ModelSpec" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) PqxdhDeploymentInterface.Mode.P

/-- Every original callback preserves its concrete ledger and aligned roster facts. -/
theorem source_inv (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (query : (ModelSpec).Domain)
    (before : Record) (held : RegistrationNativePlatformPublicAdapterLiveFsStopLaws.Inv configuration created credential before)
    (result : (ModelSpec).Range query × Record)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
      configuration created credential correct serverKid bounds .P query).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsStopLaws.Inv configuration created credential result.2 := by
  cases query with
  | inl query => exact (RegistrationNativePlatformPublicAdapterLiveFsStopLaws.record_step
      configuration created credential correct serverKid bounds .P query before held result supported).1
  | inr request =>
    exact RegistrationNativePlatformPublicAdapterLiveFsStopLaws.read_step
      configuration created credential correct serverKid bounds .P request before held result supported

/-- Refused reads preserve the same actual law facts as the original callbacks. -/
theorem stopped_inv (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    {budget : PqxdhDeploymentInterface.Budget} (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (query : (ModelSpec).Domain)
    (before : Record × Bool) (held : RegistrationNativePlatformPublicAdapterLiveFsStopLaws.Inv configuration created credential before.1)
    (result : (ModelSpec).Range query × (Record × Bool))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped
      configuration created credential correct target serverKid bounds .P query).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsStopLaws.Inv configuration created credential result.2.1 := by
  cases query with
  | inl query =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨actual, called, rfl⟩ := supported
    exact source_inv configuration created credential correct serverKid bounds (.inl query) before.1 held actual called
  | inr request =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped, StateT.run] at supported
    split at supported
    · simp only [support_pure, Set.mem_singleton_iff] at supported
      cases supported
      exact held
    · simp only [support_map, Set.mem_image] at supported
      obtain ⟨actual, called, rfl⟩ := supported
      exact source_inv configuration created credential correct serverKid bounds (.inr request) before.1 held actual called

/-- The private client policy makes exactly the original refusal decision at an aligned source state. -/
theorem stopped_query (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    {budget : PqxdhDeploymentInterface.Budget} (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (query : (ModelSpec).Domain)
    (before : Record × Bool) (held : RegistrationNativePlatformPublicAdapterLiveFsStopLaws.Inv configuration created credential before.1) :
    (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped configuration created credential correct target serverKid bounds .P query).run before =
      (filtered configuration created credential correct (clientStop created credential target) serverKid bounds query).run before := by
  cases query with
  | inl query => rfl
  | inr request =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped, filtered, StateT.run,
      triggered_client configuration created credential target before.1 held request]

/-- The full original stopped program equals the program with the executable private client policy. -/
theorem stopped_filtered {Value : Type} (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    {budget : PqxdhDeploymentInterface.Budget} (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (work : OracleComp (ModelSpec) Value)
    (before : Record × Bool) (held : RegistrationNativePlatformPublicAdapterLiveFsStopLaws.Inv configuration created credential before.1) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped configuration created credential correct target serverKid bounds .P) work).run before =
      (simulateQ (filtered configuration created credential correct (clientStop created credential target) serverKid bounds) work).run before := by
  have same := OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
    (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped configuration created credential correct target serverKid bounds .P)
    (filtered configuration created credential correct (clientStop created credential target) serverKid bounds)
    (fun current => RegistrationNativePlatformPublicAdapterLiveFsStopLaws.Inv configuration created credential current.1) id
    (fun query current prior actual called => stopped_inv configuration created credential correct target serverKid bounds query current prior actual called)
    (fun query current prior => by
      simpa only [Prod.map_def, id_eq, Prod.mk.eta, id_map'] using
        stopped_query configuration created credential correct target serverKid bounds query current prior)
    work before held
  simpa only [Prod.map_def, id_eq, Prod.mk.eta, id_map'] using same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStop.source_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStop.source_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStop.stopped_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStop.stopped_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStop.stopped_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStop.stopped_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStop.stopped_filtered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStop.stopped_filtered

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStop.stopped_filtered includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStop.stopped_inv, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStop.stopped_query]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStop.stopped_query includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.triggered_client]
