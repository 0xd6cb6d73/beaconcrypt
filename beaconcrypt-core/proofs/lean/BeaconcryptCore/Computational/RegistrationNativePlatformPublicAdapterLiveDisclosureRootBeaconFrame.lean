-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishStage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep
/-! Actual rejected Finish callbacks retain every root origin, and every ordinary Build callback retains each Beacon root. The proofs preserve the original opened/stage/closed source history and joined support; no caller supplies an equation for roots or installed kernels. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFrame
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


/-- Every complete actual rejected Finish retains all earlier root origins. -/
theorem source_finish_none (before : SourceState) (index : Nat) (input : Slice U8)
    (objects : Objects)
    (backend : Backend n KemSK × (P × Log)) (seed : Shadow)
    (supported : (.ok (none, objects), backend) ∈ support
      (run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created
        (.inl (.inr (.finish index input)))) before)) :
    (scan backend.2.2 seed).roots = (scan before.backend.2.2 seed).roots := by
  let query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain := .inl (.inr (.finish index input))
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
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome] at called
  have retained := congrArg Prod.fst
    (RegistrationNativePlatformPublicAdapterLiveDisclosureFinishStage.operation_frame configuration seed created opened index input
      (.ok (none, objects), currentBackend) called)
  change (scan currentBackend.2.2 seed).roots = (scan opened.backend.2.2 seed).roots at retained
  have opening : (scan opened.backend.2.2 seed).roots = (scan before.backend.2.2 seed).roots := by
    change (scan (before.backend.2.2 ++ [.opened query (RegistrationNativePlatformPublicAdapterSourceEvents.store before)]) seed).roots = _
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append]
    rfl
  rw [← eventsEq, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append]
  change (scan currentBackend.2.2 seed).roots = _
  exact retained.trans opening

local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential

/-- A rejected Finish in the original joined execution frames the complete root map. -/
theorem finish_none (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (before after : Joint) (index : Nat) (input : Slice U8) (seed : Shadow)
    (supported : (none, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.finish index input)))).run before)) :
    (scan after.1.2 seed).roots = (scan before.1.2 seed).roots := by
  have paired := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support configuration created credential correct
    (.inl (.inr (.finish index input))) before after none supported
  have called := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source configuration created credential
    (.inl (.inr (.finish index input))) before.1 after.1 none paired.1
  exact source_finish_none configuration created
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before.1) index input
    (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1))
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1).backend seed called

/-- Every normal Build response retains every Beacon origin, including rejection and successful Server-peer installation. -/
theorem build (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (before after : Joint) (handle : Nat) (payload : Option (Slice U8))
    (reply : Option PqxdhServerRegistrationPublication.Response) (index : Nat)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.build handle payload)))).run before)) :
    (scan after.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots (.beacon index) =
      (scan before.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots (.beacon index) := by
  classical
  cases reply with
  | none =>
    exact congrFun (RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame.build_none
      configuration created credential correct before after handle payload
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty supported) (.beacon index)
  | some response =>
    obtain ⟨token, origin, present, root, assigned, ordinal, kind⟩ :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth.joint
        configuration created credential correct before after handle payload response supported
    rw [assigned, Function.update_of_ne (by simp)]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFrame.source_finish_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFrame.source_finish_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFrame.finish_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFrame.finish_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFrame.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFrame.build
