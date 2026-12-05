-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBundleRoots
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterBuildLoggedPhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterPinArrays
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterConfiguration
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryExperiment
/-! Non-registration-birth callbacks preserve actual recorded-root coverage and positions through the maintained logged source carrier. The complete chronological tape and concrete native marginal are derived internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep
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
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded (RecordedWorld)

def Quiet : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain → Prop
  | .inl (.inr (.build _ _)) | .inl (.inr (.finish _ _)) => False
  | _ => True

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
private theorem native_quiet (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (quiet : Quiet query) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietNative.RawQuiet
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query) := by
  cases query with
  | inr refused => cases refused <;> trivial
  | inl query => cases query with
    | inl coin => trivial
    | inr command => cases command <;> trivial

omit [PublicWrapperPlatform.CryptoOperations] in
private theorem low_step (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (quiet : Quiet query)
    (before after : RegistrationNativeExperiment.State n KemSK source × P)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (shadow : Shadow)
    (invariant : RecordedWorld setup shadow before.1.server.world.world.1)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential query).run before)) :
    RecordedWorld setup shadow after.1.server.world.world.1 := by
  have allowed := native_quiet query quiet
  unfold RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel at supported
  rw [QueryImpl.apply_compose] at supported
  cases query with
  | inl query => cases query with
    | inl coin =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, simulateQ_spec_query] at supported
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietNative.raw_step setup shadow configuration created credential
        (.inl coin) allowed before.1 before.2 ((reply, after.1), after.2) invariant
        ((RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mp supported)
    | inr command =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, simulateQ_spec_query] at supported
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietNative.raw_step setup shadow configuration created credential
        (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command)) allowed before.1 before.2
        ((reply, after.1), after.2) invariant
        ((RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mp supported)
  | inr refused => cases refused with
    | serverSend identifier bytes oversized =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, simulateQ_spec_query] at supported
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietNative.raw_step setup shadow configuration created credential
        (.inr (.serverSend identifier bytes)) allowed before.1 before.2 ((reply, after.1), after.2) invariant
        ((RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mp supported)
    | beaconSend owner bytes oversized =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, simulateQ_spec_query] at supported
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietNative.raw_step setup shadow configuration created credential
        (.inr (.beaconSend owner bytes)) allowed before.1 before.2 ((reply, after.1), after.2) invariant
        ((RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mp supported)

/-- The maintained logged SDK callback itself preserves actual recorded-root coverage and all positions under a fixed root table; its native marginal is derived from its actual sampled packet. -/
theorem native_step (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (quiet : Quiet query)
    (before after : Base) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (shadow : Shadow)
    (invariant : RecordedWorld setup shadow before.1.1.1.1.server.world.world.1)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before)) :
    RecordedWorld setup shadow after.1.1.1.1.server.world.world.1 := by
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
  exact low_step configuration created credential query quiet before.1.1.1 after.1.1.1 reply shadow invariant core

local notation "Log" => RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P
local notation "Event" => RegistrationNativePlatformPublicAdapterSourceEvents.Event
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan)

omit primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
private theorem closed_roots (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (quiet : Quiet query)
    (reply : RustM (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × Objects)) (shadow : Shadow) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.close query reply shadow).roots = shadow.roots := by
  cases query with
  | inr refused => rfl
  | inl query => cases query with
    | inl coin => rfl
    | inr command => cases command <;> first | rfl | exact quiet.elim

omit primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
private theorem callback_roots (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (quiet : Quiet query)
    (operation : State → ProbComp (RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P
      (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)))
    (kept : ∀ before result seed, result ∈ support (operation before) →
      (scan result.2.2.2 seed).roots = (scan before.backend.2.2 seed).roots)
    (before : State) (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P
      (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)) (seed : Shadow)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterSourceEvents.callback query operation before)) :
    (scan result.2.2.2 seed).roots = (scan before.backend.2.2 seed).roots := by
  simp only [RegistrationNativePlatformPublicAdapterSourceEvents.callback, bind_pure_comp, support_map] at supported
  obtain ⟨middle, called, rfl⟩ := supported
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append]
  change (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.close query middle.1 (scan middle.2.2.2 seed)).roots = _
  rw [closed_roots query quiet, kept _ middle seed called]
  change (scan (before.backend.2.2 ++ [RegistrationNativePlatformPublicAdapterSourceEvents.Event.opened query (RegistrationNativePlatformPublicAdapterSourceEvents.store before)]) seed).roots = _
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append]
  rfl

omit primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
private theorem lift_roots {A : Type}
    (operation : RegistrationNativePlatformPublicAdapterSourceRuntime.M n KemSK R P A)
    (before : State) (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P A) (seed : Shadow)
    (supported : result ∈ support (run (RegistrationNativePlatformPublicAdapterSourceLogLift.lift operation) before)) :
    (scan result.2.2.2 seed).roots = (scan before.backend.2.2 seed).roots := by
  rw [RegistrationNativePlatformPublicAdapterSourceLogLift.run_lift, support_map] at supported
  obtain ⟨inner, _called, same⟩ := supported
  have tape : before.backend.2.2 = result.2.2.2 := congrArg (fun result => result.2.2.2) same
  rw [← tape]

private theorem stages_roots (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (quiet : Quiet query)
    (before : State) (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P
      (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)) (seed : Shadow)
    (supported : result ∈ support (run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages configuration created query) before)) :
    (scan result.2.2.2 seed).roots = (scan before.backend.2.2 seed).roots := by
  cases query with
  | inr refused => exact lift_roots _ before result seed supported
  | inl query => cases query with
    | inl coin => exact lift_roots _ before result seed supported
    | inr command => cases command with
      | build handle payload | finish owner packet => exact quiet.elim
      | bundle owner =>
        rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages, RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome] at supported
        exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBundleRoots.operation_preserved
          configuration created seed before owner result supported
      | _ => exact lift_roots _ before result seed supported

/-- Every actual non-birth source callback retains the exact preceding source root table, including genuine Bundle hash/sign stages and all failure outcomes. -/
theorem source_roots (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (quiet : Quiet query)
    (before : State) (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P
      (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)) (seed : Shadow)
    (supported : result ∈ support (run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created query) before)) :
    (scan result.2.2.2 seed).roots = (scan before.backend.2.2 seed).roots := by
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter, RegistrationNativePlatformPublicAdapterSourceLogLift.run_callback] at supported
  exact callback_roots query quiet _ (stages_roots configuration created query quiet) before result seed supported

/-- The original maintained logged callback's root table is unchanged, using its actual source support internally. -/
theorem roots_step (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (quiet : Quiet query)
    (before after : Base) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (seed : Shadow)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before)) :
    (scan after.2 seed).roots = (scan before.2 seed).roots := by
  exact source_roots configuration created query quiet _ _ seed
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source configuration created credential query before after reply supported)

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
private theorem recorded_roots (left right : Shadow) (world : PqxdhRecordLiftWorld.State n)
    (same : left.roots = right.roots) : RecordedWorld setup left world ↔ RecordedWorld setup right world := by
  unfold RecordedWorld RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.origins
  rw [same]

/-- The actual maintained non-birth callback preserves its complete recorded-origin invariant under the newly extended chronological source tape. -/
theorem query (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (quiet : Quiet query)
    (before after : Base) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (seed : Shadow)
    (invariant : RecordedWorld setup (scan before.2 seed) before.1.1.1.1.server.world.world.1)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before)) :
    (scan after.2 seed).roots = (scan before.2 seed).roots ∧
      RecordedWorld setup (scan after.2 seed) after.1.1.1.1.server.world.world.1 := by
  have same := roots_step configuration created credential query quiet before after reply seed supported
  refine ⟨same, ?_⟩
  exact (recorded_roots (scan before.2 seed) (scan after.2 seed) _ same.symm).mp
    (native_step configuration created credential query quiet before after reply (scan before.2 seed) invariant supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.native_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.native_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.source_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.source_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.roots_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.roots_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.query
