-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep
/-! A successful actual full source Finish assigns the exact reached first-record initializer and completed kernel to its own owner at the true callback ordinal. Every chronological source receipt is retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconBirth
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


/-- The complete literal successful source Finish records its own Beacon birth and preserves every earlier root mapping at the actual source callback ordinal. -/
theorem callback (before : SourceState) (index : Nat) (input : Slice U8)
    (application : Pqxdh.Bytes) (objects : Objects) (backend : Backend n KemSK × (P × Log)) (seed : Shadow)
    (supported : (.ok (some application, objects), backend) ∈ support
      (run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created
        (.inl (.inr (.finish index input)))) before)) :
    ∃ (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon)
      (origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin),
      origin.birth = .beacon initial completed ∧
      (scan backend.2.2 seed).roots = Function.update (scan before.backend.2.2 seed).roots (.beacon index) (some origin) ∧
      origin.callback = (scan before.backend.2.2 seed).position + 1 ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource.stages backend.2.2 =
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource.stages before.backend.2.2 ++
          [.beaconFirstRecord initial (.ok (.Ok completed))] ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.Positioned setup.source origin.birth := by
  let query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain := .inl (.inr (.finish index input))
  let opened := RegistrationNativePlatformPublicAdapterSourceEvents.append before
    (.opened query (RegistrationNativePlatformPublicAdapterSourceEvents.store before))
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_callback] at supported
  simp only [RegistrationNativePlatformPublicAdapterSourceEvents.callback, bind_pure_comp, support_map] at supported
  obtain ⟨⟨word, currentBackend⟩, called, same⟩ := supported
  have wordEq : word = .ok (some application, objects) := congrArg Prod.fst same
  have eventsEq := congrArg (fun result => result.2.2.2) same
  rw [wordEq] at called eventsEq
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome] at called
  obtain ⟨self, initial, completed, _found, positioned, stages, _installed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep.operation_success configuration created opened index input
      application objects currentBackend called
  let origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin :=
    ⟨(scan before.backend.2.2 seed).position + 1, .beacon initial completed⟩
  have opening : scan opened.backend.2.2 seed =
      {scan before.backend.2.2 seed with position := (scan before.backend.2.2 seed).position + 1, pending := none} := by
    change scan (before.backend.2.2 ++ [.opened query (RegistrationNativePlatformPublicAdapterSourceEvents.store before)]) seed = _
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append]
    rfl
  refine ⟨initial, completed, origin, rfl, ?_, rfl, ?_, positioned⟩
  · rw [← eventsEq, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append]
    change (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.close query (.ok (some application, objects))
      (scan currentBackend.2.2 seed)).roots = _
    rw [stages, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append, opening]
    rfl
  · rw [← eventsEq]
    change RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource.stages
      (currentBackend.2.2 ++ [.closed query (.ok (some application, objects)) (currentBackend.1, currentBackend.2.1)]) = _
    rw [stages]
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource.stages,
      opened, RegistrationNativePlatformPublicAdapterSourceEvents.append, List.filterMap_append, List.filterMap_cons,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource.select, List.filterMap_nil, List.append_nil]

/-- The actual original joined callback records this same successful source Beacon birth and ordinal, with the full prior root table retained. -/
theorem joint (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (before after : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential)
    (index : Nat) (input : Slice U8) (application : Pqxdh.Bytes)
    (supported : (some application, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.finish index input)))).run before)) :
    ∃ (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon)
      (origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin),
      origin.birth = .beacon initial completed ∧
      (scan after.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots =
        Function.update (scan before.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots
          (.beacon index) (some origin) ∧
      origin.callback = (scan before.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).position + 1 ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource.stages after.1.2 =
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource.stages before.1.2 ++
          [.beaconFirstRecord initial (.ok (.Ok completed))] ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.Positioned setup.source origin.birth := by
  have paired := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support configuration created credential correct
    (.inl (.inr (.finish index input))) before after (some application) supported
  have called := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source configuration created credential
    (.inl (.inr (.finish index input))) before.1 after.1 (some application) paired.1
  exact callback configuration created
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before.1)
      index input application
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1))
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1).backend
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconBirth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconBirth.callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconBirth.callback

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconBirth.joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconBirth.joint
