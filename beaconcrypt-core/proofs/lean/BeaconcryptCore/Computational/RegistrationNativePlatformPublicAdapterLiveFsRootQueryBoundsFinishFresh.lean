import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsObservation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsCollectorPrefix
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide
-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageObservation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep
/-! A successful actual joined Beacon Finish assigns the identical source first-record initializer to its original privately collected root request. Source Stage and root-aware annotation are equated inside the existing joint execution; no kernel or root is inverted. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsFinishFresh
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)


open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded (RecordedObjects RecordedWorld)
open RegistrationNativePlatformSdkReification (Backend)
local notation "Shadow" => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State
local notation "Objects" => RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R
local notation "SourceState" => RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P
local notation "Log" => RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P
abbrev State := RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential



local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
local notation "Stage" => RegistrationNativePlatformPublicAdapterSourceTrace.Stage
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (empty)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource (stages)

/-- A successful actual Finish appends a fixed root reply for the installed Beacon birth, even with arbitrary prior collector roots. -/
theorem fresh_birth (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (before after : Joint) (index : Nat) (input : Slice U8) (application : Pqxdh.Bytes)
    (supported : (some application, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.finish index input)))).run before)) :
    ∃ (origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin),
      (scan after.1.2 empty).roots = Function.update (scan before.1.2 empty).roots (.beacon index) (some origin) ∧
      (∃ initial completed, origin.birth = .beacon initial completed) ∧
      core.option.Option.Some origin.birth.root.bytes ∈
        RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.newObs before.2.2 after.2.2 := by
  obtain ⟨sourceInitial, sourceCompleted, origin, kind, installed, ordinal, sourceStages, positioned⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconBirth.joint configuration created credential correct
      before after index input application supported
  obtain ⟨later, sameStages, rootSupported⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageObservation.success configuration created credential correct
      index input before after application supported
  let reset : Joint := (before.1, (before.2.1, {before.2.2 with roots := []}))
  have resetState : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential reset =
      RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsCollectorPrefix.clear
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before) := rfl
  obtain ⟨fresh, freshSupported, prefixed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsCollectorPrefix.annotated_low_reset setup checks rootImplementation
      (.inl (.inr (.finish index input)))
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential after)
      (stages before.1.2) later (some application) rootSupported
  rw [← resetState] at freshSupported
  obtain ⟨agreed, initial, completed, witnessed, began, agreementEq, actualStages⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishBirth.low configuration created credential
      index input reset fresh application (stages before.1.2) later freshSupported
  have both := actualStages.symm.trans (sameStages.symm.trans sourceStages)
  have singleton : [RegistrationNativePlatformPublicAdapterSourceTrace.Stage.beaconFirstRecord initial (.ok (.Ok completed))] =
      [RegistrationNativePlatformPublicAdapterSourceTrace.Stage.beaconFirstRecord sourceInitial (.ok (.Ok sourceCompleted))] := List.append_cancel_left both
  have stageEq := (List.cons.inj singleton).1
  injection stageEq with initialEq replyEq
  rw [initialEq] at agreementEq
  obtain ⟨root, present, pending, requested, replied, resumed, cleared, rootOrdinal, command, opening, reached⟩ := witnessed
  have fixed := RegistrationNativePlatformPublicAdapterArchivalRootService.pending_fixed pending root.request requested
  have rootMember : root.reply ∈ RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.fixedReplies fresh.2.roots := by
    apply List.mem_map.mpr
    refine ⟨root, ?_, rfl⟩
    exact List.mem_filter.mpr ⟨present, by simpa using fixed⟩
  have rootsEq : after.2.2.roots = before.2.2.roots ++ fresh.2.roots := by
    have eq := congrArg (fun state => state.2.roots) prefixed
    simpa only [RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsCollectorPrefix.prepend,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState] using eq.symm
  refine ⟨origin, installed, ⟨sourceInitial, sourceCompleted, kind⟩, ?_⟩
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.newObs, rootsEq, List.drop_append_length]
  rw [kind]
  change core.option.Option.Some sourceInitial.agreement.root.bytes ∈ _
  rw [agreementEq]
  simpa only [replied] using rootMember

/-- A supported actual Finish appends at most one fixed root reply to its private collector observation. -/
theorem fresh_length (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (before after : Joint) (index : Nat) (input : Slice U8) (application : Pqxdh.Bytes)
    (supported : (some application, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.finish index input)))).run before)) :
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.newObs before.2.2 after.2.2).length ≤ 1 := by
  let q : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain := .inl (.inr (.finish index input))
  let old := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before
  let new := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential after
  have sideSupport : ((some application, RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.newObs before.2.2 after.2.2), new) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.side setup checks rootImplementation (.inl (.inl (0, q)))).run old) := by
    rw [RegistrationNativePlatformPublicAdapterLiveFsRootFreeJoint.joint_low configuration created credential correct 0 q before,
      support_map, Set.mem_image]
    exact ⟨(some application, after), supported, rfl⟩
  have compiledSupport : ((some application, RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.newObs before.2.2 after.2.2), new.1) ∈ support
      ((simulateQ rootImplementation (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveRoot setup checks (.inl (.inl (0, q))))).run old.1) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.query_side setup checks rootImplementation (.inl (.inl (0, q))) old,
      support_map, Set.mem_image]
    exact ⟨((some application, RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.newObs before.2.2 after.2.2), new), sideSupport, rfl⟩
  exact RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsObservation.finish_run_observation_bound setup checks rootImplementation
    index input old.1 new.1 _ compiledSupport
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsFinishFresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsFinishFresh.fresh_birth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsFinishFresh.fresh_birth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsFinishFresh.fresh_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsFinishFresh.fresh_length
