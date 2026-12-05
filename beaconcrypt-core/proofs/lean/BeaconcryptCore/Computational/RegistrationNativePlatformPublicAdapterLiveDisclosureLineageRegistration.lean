-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAssign
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildNone
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishStage
/-! Actual successful source registration operations join their chronological stage birth to the exact installed source stream. The root table and kernel positions come from the same supported execution; no caller root, post-kernel or whole-run equality is an input. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistration
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (Origin Birth scan close)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded (origins RecordedObjects)
open RegistrationNativePlatformSdkReification (Backend)
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
local notation "Shadow" => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State
local notation "Objects" => RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R

private theorem roots_congr (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (views : AdapterPublicWrapperStorage.Views) (before after : Shadow) (objects : Objects)
    (same : before.roots = after.roots) (invariant : RecordedObjects source views before objects) :
    RecordedObjects source views after objects := by
  constructor
  · intro owner kernel selected
    obtain ⟨origin, recorded⟩ := invariant.1 owner kernel selected
    exact ⟨origin, (congrFun same owner).symm.trans recorded⟩
  · have pairs : origins source after = origins source before := by
      funext owner
      simp only [origins, ← same]
    rw [pairs]
    exact invariant.2

private theorem kernels_congr (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (views : AdapterPublicWrapperStorage.Views) (shadow : Shadow) (before after : Objects)
    (same : ∀ owner, RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views owner after =
      RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views owner before)
    (invariant : RecordedObjects source views shadow before) : RecordedObjects source views shadow after := by
  constructor
  · intro owner current selected
    exact invariant.1 owner current ((same owner).symm.trans selected)
  · intro owner current selected
    exact invariant.2 owner current ((same owner).symm.trans selected)

variable [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
local notation "State" => RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P
local notation "Log" => RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P

omit [FrameDispatchFallback.Operations] in
/-- Successful actual source Finish installs only the root receipt produced by its own source first-record stage. -/
theorem finish (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (before : State) (index : Nat) (input : Slice U8)
    (application : Pqxdh.Bytes) (objects : Objects) (backend : Backend n KemSK × (P × Log)) (seed : Shadow)
    (supported : (.ok (some application, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation configuration created before index input))
    (prior : RecordedObjects setup.source configuration.views (scan before.backend.2.2 seed)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) :
    RecordedObjects setup.source configuration.views
      (close (.inl (.inr (.finish index input))) (.ok (some application, objects)) (scan backend.2.2 seed)) objects := by
  obtain ⟨self, initial, completed, _selected, born, tape, actualObjects⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep.operation_success
      configuration created before index input application objects backend supported
  let previous := scan before.backend.2.2 seed
  let origin : Origin := ⟨previous.position, .beacon initial completed⟩
  let current : beaconcrypt_public_wrapper.beacon.Beacon := {self with
    identity_key_kid := completed.binding.assigned_key_id
    state := .Established completed.control completed.binding ⟨⟨some completed.kernel⟩⟩}
  have server : objects.server = before.server := congrArg (fun objects => objects.server) actualObjects
  have beacons : objects.beacons = Function.update before.beacons index (some current) :=
    congrArg (fun objects => objects.beacons) actualObjects
  have positioned := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAssign.beacon_positioned
    setup.source.crypto configuration.views (origins setup.source previous) index
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) objects current completed.kernel
      prior.2 born rfl server beacons
  have assigned := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAssign.assign setup.source configuration.views
    previous (.beacon index) origin (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) objects prior
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAssign.beacon_inherited configuration.views index
        (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) objects current server beacons) positioned
  have staged : scan backend.2.2 seed = {previous with pending := some origin} := by
    rw [tape, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append]
    rfl
  apply roots_congr setup.source configuration.views _ _ objects _ assigned
  rw [staged]
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Successful actual source Build joins its own moved token, reached source birth and returned assigned handle while preserving every earlier root-covered stream. -/
theorem build (before : State) (handle : Nat) (payload : Option (Slice U8))
    (response : PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × Log)) (seed : Shadow)
    (supported : (.ok (some response, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation configuration before handle payload))
    (prior : RecordedObjects setup.source configuration.views (scan before.backend.2.2 seed)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) :
    RecordedObjects setup.source configuration.views
      (close (.inl (.inr (.build handle payload))) (.ok (some response, objects)) (scan backend.2.2 seed)) objects := by
  obtain ⟨token, initial, hashed, selected, root, staged⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.operation
      configuration before handle payload response objects backend seed supported
  let previous := scan before.backend.2.2 seed
  let origin : Origin := ⟨previous.position, .server initial hashed⟩
  have oldServer : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.ServerPositioned setup.source.crypto
      configuration.views (fun identifier => origins setup.source previous (.serverPeer identifier)) before.server := by
    intro identifier kernel found
    exact prior.2 (.serverPeer identifier) kernel found
  obtain ⟨actualToken, tokenFound, serverPositions⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureBuildSourceStep.operation_success
      configuration before handle payload response objects backend supported _ oldServer
  have tokenEq : actualToken = token := Option.some.inj (tokenFound.symm.trans selected)
  subst actualToken
  have pairs : RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPeers.serverOrigins setup.source token.registration.agreement.root =
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth := by
    rw [← root]
    rfl
  rw [pairs] at serverPositions
  have beacons := RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame.operation
    configuration before handle payload (some response) objects backend supported
  obtain ⟨remote, peers⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame.operation_peers
    configuration before handle payload response objects backend supported
  have positioned := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAssign.server_positioned
    setup.source.crypto configuration.views (origins setup.source previous) response.keyId
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) objects prior.2 serverPositions beacons
  have assigned := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAssign.assign setup.source configuration.views
    previous (.serverPeer response.keyId) origin (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) objects prior
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAssign.server_inherited configuration.views response.keyId
        (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) objects remote peers beacons) positioned
  apply roots_congr setup.source configuration.views _ _ objects _ assigned
  rw [staged]
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A normal rejected source Build retains every actual old root receipt and stream, even if it reached a first-record stage before a later refusal. -/
theorem build_none (before : State) (handle : Nat) (payload : Option (Slice U8))
    (objects : Objects) (backend : Backend n KemSK × (P × Log)) (seed : Shadow)
    (supported : (.ok (none, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation configuration before handle payload))
    (prior : RecordedObjects setup.source configuration.views (scan before.backend.2.2 seed)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) :
    RecordedObjects setup.source configuration.views
      (close (.inl (.inr (.build handle payload))) (.ok (none, objects)) (scan backend.2.2 seed)) objects := by
  have peers := RegistrationNativePlatformPublicAdapterLiveDisclosureBuildNone.operation
    configuration before handle payload objects backend supported
  have beacons := RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame.operation
    configuration before handle payload none objects backend supported
  have same : ∀ owner, RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel configuration.views owner objects =
      RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel configuration.views owner
        (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) := by
    intro owner
    cases owner with
    | serverPeer identifier =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel, peers,
        RegistrationNativePlatformPublicAdapterSourceRuntime.objects]
    | beacon index =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel, beacons,
        RegistrationNativePlatformPublicAdapterSourceRuntime.objects]
  have retained := kernels_congr setup.source configuration.views (scan before.backend.2.2 seed)
    (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) objects same prior
  have frame := RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.operation_frame
    configuration before handle payload none objects backend seed supported
  apply roots_congr setup.source configuration.views _ _ objects _ retained
  change (scan before.backend.2.2 seed).roots = (scan backend.2.2 seed).roots
  exact frame.1.symm

omit [FrameDispatchFallback.Operations] in
/-- A normal rejected or inactive source Finish retains all earlier actual root receipts and every source kernel. -/
theorem finish_none (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (before : State) (index : Nat) (input : Slice U8) (objects : Objects)
    (backend : Backend n KemSK × (P × Log)) (seed : Shadow)
    (supported : (.ok (none, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation configuration created before index input))
    (prior : RecordedObjects setup.source configuration.views (scan before.backend.2.2 seed)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) :
    RecordedObjects setup.source configuration.views
      (close (.inl (.inr (.finish index input))) (.ok (none, objects)) (scan backend.2.2 seed)) objects := by
  have same := RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep.operation_none_kernel
    configuration created before index input objects backend supported
  have retained := kernels_congr setup.source configuration.views (scan before.backend.2.2 seed)
    (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) objects same prior
  have frame := RegistrationNativePlatformPublicAdapterLiveDisclosureFinishStage.operation_frame
    configuration seed created before index input (.ok (none, objects), backend) supported
  apply roots_congr setup.source configuration.views _ _ objects _ retained
  change (scan before.backend.2.2 seed).roots = (scan backend.2.2 seed).roots
  exact (congrArg Prod.fst frame).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistration
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistration.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistration.finish
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistration.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistration.build
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistration.build_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistration.build_none
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistration.finish_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistration.finish_none
