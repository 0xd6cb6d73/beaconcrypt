-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBundleRoots
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterBuildLoggedPhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterPinArrays
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterConfiguration
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryExperiment
/-! Current non-install callbacks preserve Server counter lower bounds through the maintained logged source Carrier. Their native marginal is derived from the same actual sampled callback packet. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuietStep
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
local notation "Shadow" => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State
local notation "Private" => RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential
local notation "model" => RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) configuration created credential
local notation "calls" => RegistrationNativePlatformPublicAdapterDispatcher.calls (n := n) configuration created credential
open RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorWorld (WorldFloor)

def Quiet : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain → Prop
  | .inl (.inr (.build _ _)) | .inl (.inr (.finish _ _)) => False
  | _ => True

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
private theorem native_quiet (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (quiet : Quiet query) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuiet.RawQuiet
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query) := by
  cases query with
  | inr refused => cases refused <;> trivial
  | inl query => cases query with
    | inl coin => trivial
    | inr command => cases command <;> trivial

omit [PublicWrapperPlatform.CryptoOperations] in
private theorem low_step (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (quiet : Quiet query)
    (before after : RegistrationNativeExperiment.State n KemSK source × P)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (floor : Nat)
    (invariant : WorldFloor floor before.1.server.world.world.1)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential query).run before)) :
    WorldFloor floor after.1.server.world.world.1 := by
  have allowed := native_quiet query quiet
  unfold RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel at supported
  rw [QueryImpl.apply_compose] at supported
  cases query with
  | inl query => cases query with
    | inl coin =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, simulateQ_spec_query] at supported
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuiet.raw_step setup floor configuration created credential
        (.inl coin) allowed before.1 before.2 ((reply, after.1), after.2) invariant
        ((RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mp supported)
    | inr command =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, simulateQ_spec_query] at supported
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuiet.raw_step setup floor configuration created credential
        (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command)) allowed before.1 before.2
        ((reply, after.1), after.2) invariant
        ((RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mp supported)
  | inr refused => cases refused with
    | serverSend identifier bytes oversized =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, simulateQ_spec_query] at supported
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuiet.raw_step setup floor configuration created credential
        (.inr (.serverSend identifier bytes)) allowed before.1 before.2 ((reply, after.1), after.2) invariant
        ((RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mp supported)
    | beaconSend owner bytes oversized =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, simulateQ_spec_query] at supported
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuiet.raw_step setup floor configuration created credential
        (.inr (.beaconSend owner bytes)) allowed before.1 before.2 ((reply, after.1), after.2) invariant
        ((RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mp supported)

/-- The maintained logged SDK callback preserves the Server floor through the native marginal of its actual sampled packet. -/
theorem native_step (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (quiet : Quiet query)
    (before after : Base) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (floor : Nat)
    (invariant : WorldFloor floor before.1.1.1.1.server.world.world.1)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before)) :
    WorldFloor floor after.1.1.1.1.server.world.world.1 := by
  have erased := RegistrationNativePlatformPublicAdapterLoggedJoint.program_erase configuration created credential
    (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query query) before
  simp only [simulateQ_spec_query] at erased
  have sdk : (reply, after.1) ∈ support
      ((RegistrationNativePlatformExtractedSdkPublic.handler Private model calls query).run before.1) := by
    rw [← erased, support_map]
    exact ⟨(reply, after), supported, rfl⟩
  have audit : (reply, after.1.1) ∈ support ((model query).run before.1.1) := by
    have law := RegistrationNativePlatformExtractedSdkPublic.query Private model calls query before.1
    simp only [RegistrationNativePlatformExtractedSdkPublic.project] at law
    rw [← law, support_map]
    exact ⟨(reply, after.1), sdk, rfl⟩
  have core : (reply, after.1.1.1) ∈ support
      ((RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential query).run before.1.1.1) := by
    rw [← RegistrationNativePlatformPublicAdapterAuditLowModel.native_query configuration created credential query before.1.1, support_map]
    exact ⟨(reply, after.1.1), audit, rfl⟩
  exact low_step configuration created credential query quiet before.1.1.1 after.1.1.1 reply floor invariant core


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuietStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuietStep.native_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuietStep.native_step
