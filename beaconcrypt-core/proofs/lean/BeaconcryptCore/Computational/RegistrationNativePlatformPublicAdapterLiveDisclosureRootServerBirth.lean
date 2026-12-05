-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep
/-! A successful actual full source Build assigns its own reached first-record origin, at the root of the exact token moved by that callback. The actual chronological opening/stages/closing remain intact; no root is recovered from a postkernel or from public-key equality. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth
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

/-- The complete actual source Build records the consumed token's root at the actual returned peer, retaining every earlier peer origin and the true Build callback ordinal. -/
theorem callback (before : SourceState) (handle : Nat) (payload : Option (Slice U8))
    (response : PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × Log)) (seed : Shadow)
    (supported : (.ok (some response, objects), backend) ∈ support
      (run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created
        (.inl (.inr (.build handle payload)))) before)) :
    ∃ token origin, before.tokens handle = some token ∧
      origin.birth.root = token.registration.agreement.root ∧
      (scan backend.2.2 seed).roots = Function.update (scan before.backend.2.2 seed).roots
        (.serverPeer response.keyId) (some origin) ∧
      origin.callback = (scan before.backend.2.2 seed).position + 1 ∧
      ∃ initial hashed, origin.birth = .server initial hashed := by
  let query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain := .inl (.inr (.build handle payload))
  let opened := RegistrationNativePlatformPublicAdapterSourceEvents.append before
    (.opened query (RegistrationNativePlatformPublicAdapterSourceEvents.store before))
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_callback] at supported
  simp only [RegistrationNativePlatformPublicAdapterSourceEvents.callback, bind_pure_comp, support_map] at supported
  obtain ⟨⟨word, currentBackend⟩, called, same⟩ := supported
  have wordEq : word = .ok (some response, objects) := congrArg Prod.fst same
  have eventsEq := congrArg (fun result => result.2.2.2) same
  rw [wordEq] at called eventsEq
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome,
    ← RegistrationNativePlatformPublicAdapterBuildLoggedActualSource.operation_source configuration opened handle payload] at called
  obtain ⟨token, initial, hashed, found, root, stages⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.operation configuration opened handle payload response objects currentBackend seed called
  let origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin :=
    ⟨(scan before.backend.2.2 seed).position + 1, .server initial hashed⟩
  have opening : scan opened.backend.2.2 seed =
      {scan before.backend.2.2 seed with position := (scan before.backend.2.2 seed).position + 1, pending := none} := by
    change scan (before.backend.2.2 ++ [.opened query (RegistrationNativePlatformPublicAdapterSourceEvents.store before)]) seed = _
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append]
    rfl
  refine ⟨token, origin, found, root, ?_, rfl, initial, hashed, rfl⟩
  rw [← eventsEq, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append]
  change (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.close query (.ok (some response, objects))
    (scan currentBackend.2.2 seed)).roots = _
  rw [stages, opening]
  rfl

local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential

/-- The actual new Server peer birth is linked to the original authentication and root demand of the same consumed source session. -/
theorem built (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (before after : Joint) (handle : Nat) (payload : Option (Slice U8))
    (response : PqxdhServerRegistrationPublication.Response)
    (prior : RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Invariant configuration created credential before)
    (supported : (some response, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.build handle payload)))).run before)) :
    ∃ origin authentication,
      (scan after.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots (.serverPeer response.keyId) = some origin ∧
      origin.birth.root = authentication.registration.agreement.root ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) after.2.2 handle authentication ∧
      origin.callback = (scan before.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).position + 1 ∧
      ∃ initial hashed, origin.birth = .server initial hashed := by
  have paired := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support configuration created credential correct
    (.inl (.inr (.build handle payload))) before after (some response) supported
  have called := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source configuration created credential
    (.inl (.inr (.build handle payload))) before.1 after.1 (some response) paired.1
  obtain ⟨token, origin, present, root, assigned, position, kind⟩ := callback configuration created
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before.1)
      handle payload response
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1))
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1).backend
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty called
  obtain ⟨authentication, recorded, equal⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.lookup
    configuration created credential before.1 RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty prior.1.2 handle token present
  obtain ⟨accepted, birth, receipt, reached, matched, ordinal, command, frontier⟩ := prior.2 handle authentication recorded
  have extended := RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.query_prefix configuration created credential correct
    (.inl (.inr (.build handle payload))) before after (some response) supported
  refine ⟨origin, authentication, ?_, root.trans (congrArg (fun registration : peer.ConsumedRegistration => registration.agreement.root) equal.symm),
    ⟨accepted, birth, receipt, RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.retained extended receipt.root reached,
      matched, ordinal, command, frontier⟩, position, kind⟩
  change (scan after.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots =
    Function.update (scan before.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots
      (.serverPeer response.keyId) (some origin) at assigned
  rw [assigned, Function.update_self]

/-- The same complete joined source callback has its exact whole peer-root assignment and literal Server birth constructor. -/
theorem joint (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (before after : Joint) (handle : Nat) (payload : Option (Slice U8))
    (response : PqxdhServerRegistrationPublication.Response)
    (supported : (some response, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.build handle payload)))).run before)) :
    ∃ token origin,
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before.1)).tokens handle = some token ∧
      origin.birth.root = token.registration.agreement.root ∧
      (scan after.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots =
        Function.update (scan before.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots
          (.serverPeer response.keyId) (some origin) ∧
      origin.callback = (scan before.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).position + 1 ∧
      ∃ initial hashed, origin.birth = .server initial hashed := by
  have paired := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support configuration created credential correct
    (.inl (.inr (.build handle payload))) before after (some response) supported
  have called := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source configuration created credential
    (.inl (.inr (.build handle payload))) before.1 after.1 (some response) paired.1
  exact callback configuration created
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before.1)
      handle payload response
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1))
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1).backend
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth.callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth.callback

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth.built' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth.built

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth.joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth.joint
