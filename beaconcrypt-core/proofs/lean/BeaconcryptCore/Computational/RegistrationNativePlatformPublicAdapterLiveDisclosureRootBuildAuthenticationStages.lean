-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBundleRoots
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterBuildLoggedPhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterPinArrays
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterConfiguration
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryExperiment
/-! The actual current dispatcher maintains exact Build opening/authentication capture through all internal source stages. Openings select the original handle/token and Auth table; closings use the same actual Rust reply. All failure/malformed/refusal paths preserve their source chronology and private capture. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationStages
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
open RegistrationNativePlatformSdkReification (Backend)
open AdapterPublicServerBuildBody (Server)
open AdapterPublicServerBuildTrace (Publication)
open RegistrationNativePlatformPublicAdapterSourceTrace (Stage)
open AdapterPublicWrapperStorage
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins
local notation "codec" => RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
local notation "allocation" => RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin
local notation "helper" => RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame
local notation "writer" => RegistrationNativePlatformConcreteSource.writer configuration.reservePackets
local notation "State" => RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P
local notation "Objects" => RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R
local notation "Outcome" => RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P (Option PqxdhServerRegistrationPublication.Response)

variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
local notation "Base" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential
local notation "History" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.State
local notation "Private" => RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential
local notation "model" => RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) configuration created credential
local notation "calls" => RegistrationNativePlatformPublicAdapterDispatcher.calls (n := n) configuration created credential

open RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication (scan)
local notation "Log" => RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P
open RegistrationNativePlatformPublicAdapterSourceEvents (Event)

omit primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
/-- Arbitrary internal actual stage observations preserve the whole authentication fold. -/
theorem scan_stages (seed : History) (prior : Log)
    (stages : List RegistrationNativePlatformPublicAdapterSourceTrace.Stage) :
    scan (prior ++ stages.map Event.stage) seed = scan prior seed := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan_append]
  generalize scan prior seed = current
  induction stages with
  | nil => rfl
  | cons stage rest ih => exact ih

omit primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
private theorem lift_fold {A : Type}
    (operation : RegistrationNativePlatformPublicAdapterSourceRuntime.M n KemSK R P A)
    (before : State) (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P A) (seed : History)
    (supported : result ∈ support (run (RegistrationNativePlatformPublicAdapterSourceLogLift.lift operation) before)) :
    scan result.2.2.2 seed = scan before.backend.2.2 seed := by
  rw [RegistrationNativePlatformPublicAdapterSourceLogLift.run_lift, support_map] at supported
  obtain ⟨inner, _called, same⟩ := supported
  have tape : before.backend.2.2 = result.2.2.2 := congrArg (fun result => result.2.2.2) same
  rw [← tape]

/-- Every complete current internal callback preserves the authentication fold before its actual closing. -/
theorem stages (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State) (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P
      (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)) (seed : History)
    (supported : result ∈ support (run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages configuration created query) before)) :
    scan result.2.2.2 seed = scan before.backend.2.2 seed := by
  cases query with
  | inr refused => exact lift_fold _ before result seed supported
  | inl query => cases query with
    | inl coin => exact lift_fold _ before result seed supported
    | inr command => cases command with
      | build handle payload =>
        rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages, RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome] at supported
        rw [← RegistrationNativePlatformPublicAdapterBuildLoggedActualSource.operation_source] at supported
        exact RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.Generic.operation_preserved
          (fold := fun log => scan log seed) (neutral := scan_stages seed) setup configuration before handle payload result supported
      | bundle owner =>
        rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages, RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome] at supported
        exact RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.Generic.operation_preserved
          (fold := fun log => scan log seed) (neutral := scan_stages seed) configuration created before owner result supported
      | finish owner packet =>
        rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages, RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome] at supported
        exact RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationFinish.operation_preserved
          configuration seed created before owner packet result supported
      | _ => exact lift_fold _ before result seed supported

/-- The entire original source callback captures the exact opening handle/token/authentication before its own physical stages and closes that same outcome. -/
theorem source_callback (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State) (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P
      (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)) (seed : History)
    (supported : result ∈ support (run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created query) before)) :
    scan result.2.2.2 seed =
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.step
        (.closed query result.1 (RegistrationNativePlatformPublicAdapterSourceEvents.backend result.2))
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.step
          (.opened query (RegistrationNativePlatformPublicAdapterSourceEvents.store before)) (scan before.backend.2.2 seed)) := by
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter, RegistrationNativePlatformPublicAdapterSourceLogLift.run_callback] at supported
  simp only [RegistrationNativePlatformPublicAdapterSourceEvents.callback, bind_pure_comp, support_map] at supported
  obtain ⟨middle, called, rfl⟩ := supported
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan_append]
  change RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.step
    (.closed query middle.1 (RegistrationNativePlatformPublicAdapterSourceEvents.backend middle.2)) (scan middle.2.2.2 seed) = _
  rw [stages configuration created query _ middle seed called]
  change RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.step
    (.closed query middle.1 (RegistrationNativePlatformPublicAdapterSourceEvents.backend middle.2))
    (scan (before.backend.2.2 ++ [.opened query (RegistrationNativePlatformPublicAdapterSourceEvents.store before)]) seed) = _
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan_append]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationStages

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationStages.scan_stages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationStages.scan_stages

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationStages.stages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationStages.stages

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationStages.source_callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationStages.source_callback
