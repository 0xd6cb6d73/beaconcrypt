-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishStage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep
/-! Rejected actual Build callbacks retain every earlier root origin, and every actual Finish callback retains all Server-peer origins. The proof retains the original opening/stage/closing tape and literal source failure/result paths; it assumes no root-byte or postkernel equation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame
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


/-- A complete actual rejected Build retains all prior origins through the literal opened/stages/closed callback. -/
theorem source_build_none (before : SourceState) (handle : Nat) (payload : Option (Slice U8))
    (objects : Objects) (backend : Backend n KemSK × (P × Log)) (seed : Shadow)
    (supported : (.ok (none, objects), backend) ∈ support
      (run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created
        (.inl (.inr (.build handle payload)))) before)) :
    (scan backend.2.2 seed).roots = (scan before.backend.2.2 seed).roots := by
  let query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain := .inl (.inr (.build handle payload))
  let opened := RegistrationNativePlatformPublicAdapterSourceEvents.append before
    (.opened query (RegistrationNativePlatformPublicAdapterSourceEvents.store before))
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_callback] at supported
  simp only [RegistrationNativePlatformPublicAdapterSourceEvents.callback, bind_pure_comp, support_map] at supported
  obtain ⟨⟨word, currentBackend⟩, called, same⟩ := supported
  have wordEq : word = .ok (none, objects) := congrArg Prod.fst same
  have eventsEq := congrArg (fun result => result.2.2.2) same
  rw [wordEq] at called eventsEq
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome,
    ← RegistrationNativePlatformPublicAdapterBuildLoggedActualSource.operation_source configuration opened handle payload] at called
  have retained := RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.operation_frame configuration opened handle payload
    none objects currentBackend seed called
  have opening : (scan opened.backend.2.2 seed).roots = (scan before.backend.2.2 seed).roots := by
    change (scan (before.backend.2.2 ++ [.opened query (RegistrationNativePlatformPublicAdapterSourceEvents.store before)]) seed).roots = _
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append]
    rfl
  rw [← eventsEq, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append]
  change (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.close query (.ok (none, objects))
    (scan currentBackend.2.2 seed)).roots = _
  simpa only [query, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.close] using retained.1.trans opening

/-- Every complete actual Finish preserves each earlier Server-peer root origin, including rejected, repeated and successful Beacon completion. -/
theorem source_finish (before : SourceState) (index : Nat) (input : Slice U8)
    (reply : Option Pqxdh.Bytes) (objects : Objects)
    (backend : Backend n KemSK × (P × Log)) (seed : Shadow) (identifier : U64)
    (supported : (.ok (reply, objects), backend) ∈ support
      (run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created
        (.inl (.inr (.finish index input)))) before)) :
    (scan backend.2.2 seed).roots (.serverPeer identifier) = (scan before.backend.2.2 seed).roots (.serverPeer identifier) := by
  let query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain := .inl (.inr (.finish index input))
  let opened := RegistrationNativePlatformPublicAdapterSourceEvents.append before
    (.opened query (RegistrationNativePlatformPublicAdapterSourceEvents.store before))
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_callback] at supported
  simp only [RegistrationNativePlatformPublicAdapterSourceEvents.callback, bind_pure_comp, support_map] at supported
  obtain ⟨⟨word, currentBackend⟩, called, same⟩ := supported
  have wordEq : word = .ok (reply, objects) := congrArg Prod.fst same
  have eventsEq := congrArg (fun result => result.2.2.2) same
  rw [wordEq] at called eventsEq
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome] at called
  have retained := congrArg Prod.fst
    (RegistrationNativePlatformPublicAdapterLiveDisclosureFinishStage.operation_frame configuration seed created opened index input
      (.ok (reply, objects), currentBackend) called)
  change (scan currentBackend.2.2 seed).roots = (scan opened.backend.2.2 seed).roots at retained
  have opening : (scan opened.backend.2.2 seed).roots = (scan before.backend.2.2 seed).roots := by
    change (scan (before.backend.2.2 ++ [.opened query (RegistrationNativePlatformPublicAdapterSourceEvents.store before)]) seed).roots = _
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append]
    rfl
  have closing (current : Shadow) :
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.close query (.ok (reply, objects)) current).roots (.serverPeer identifier) =
        current.roots (.serverPeer identifier) := by
    cases reply with
    | none => rfl
    | some application =>
      cases pending : current.pending with
      | none => simp only [query, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.close, pending]
      | some origin =>
        cases birth : origin.birth <;>
          simp [query, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.close, pending, birth]
  rw [← eventsEq, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append]
  exact (closing _).trans (congrFun (retained.trans opening) (.serverPeer identifier))

local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential

/-- The same joined initialized-source callback retains every root after a rejected Build, with no additional source equation supplied. -/
theorem build_none (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (before after : Joint) (handle : Nat) (payload : Option (Slice U8)) (seed : Shadow)
    (supported : (none, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.build handle payload)))).run before)) :
    (scan after.1.2 seed).roots = (scan before.1.2 seed).roots := by
  have paired := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support configuration created credential correct
    (.inl (.inr (.build handle payload))) before after none supported
  have called := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source configuration created credential
    (.inl (.inr (.build handle payload))) before.1 after.1 none paired.1
  exact source_build_none configuration created
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before.1) handle payload
    (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1))
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1).backend seed called

/-- Every actual joined Finish, including success and native refusal, retains each Server-peer origin for the global source root induction. -/
theorem finish (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (before after : Joint) (index : Nat) (input : Slice U8) (reply : Option Pqxdh.Bytes) (seed : Shadow) (identifier : U64)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.finish index input)))).run before)) :
    (scan after.1.2 seed).roots (.serverPeer identifier) = (scan before.1.2 seed).roots (.serverPeer identifier) := by
  have paired := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support configuration created credential correct
    (.inl (.inr (.finish index input))) before after reply supported
  have called := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source configuration created credential
    (.inl (.inr (.finish index input))) before.1 after.1 reply paired.1
  exact source_finish configuration created
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before.1) index input reply
    (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1))
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1).backend seed identifier called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame.source_build_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame.source_build_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame.source_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame.source_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame.build_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame.build_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame.finish
