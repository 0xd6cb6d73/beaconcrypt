-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationStages
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep
/-! The actual successful source Build retains its exact consumed registration and original begin equation alongside the same physical first-record birth. The complete literal opening/stages/closing tape then identifies the authentication by Build occurrence and source handle, independently of equal root values. This closes a functional provenance seam; it is not a cryptographic authenticity theorem. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationBirth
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
      ∃ initial hashed, origin.birth = .server initial hashed ∧
        (∃ control pin availability application,
          RegistrationAd.ServerAdmission control pin availability token.registration.agreement application initial) := by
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
  obtain ⟨token, initial, hashed, found, began, root, stages⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.operation_began configuration opened handle payload response objects currentBackend seed called
  let origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin :=
    ⟨(scan before.backend.2.2 seed).position + 1, .server initial hashed⟩
  have opening : scan opened.backend.2.2 seed =
      {scan before.backend.2.2 seed with position := (scan before.backend.2.2 seed).position + 1, pending := none} := by
    change scan (before.backend.2.2 ++ [.opened query (RegistrationNativePlatformPublicAdapterSourceEvents.store before)]) seed = _
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append]
    rfl
  refine ⟨token, origin, found, root, ?_, rfl, initial, hashed, rfl, began⟩
  rw [← eventsEq, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append]
  change (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.close query (.ok (some response, objects))
    (scan currentBackend.2.2 seed)).roots = _
  rw [stages, opening]
  rfl


/-- The same actual successful Build fixes its exact source-token and historical Auth slot at the literal Build opening ordinal. No root, candidate or public-key equality selects this entry. -/
theorem captured (before : SourceState) (handle : Nat) (payload : Option (Slice U8))
    (response : PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × Log))
    (supported : (.ok (some response, objects), backend) ∈ support
      (run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created
        (.inl (.inr (.build handle payload)))) before)) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan backend.2.2).builds
      ((scan before.backend.2.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).position + 1) =
      some (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.capture handle
        (RegistrationNativePlatformPublicAdapterSourceEvents.store before)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan before.backend.2.2)) := by
  have folded := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationStages.source_callback
    configuration created (.inl (.inr (.build handle payload))) before (.ok (some response, objects), backend)
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.empty supported
  rw [folded]
  change (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.step
    (.opened (.inl (.inr (.build handle payload))) (RegistrationNativePlatformPublicAdapterSourceEvents.store before))
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan before.backend.2.2)).builds _ = _
  have clock : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan before.backend.2.2).authentication.position =
      (scan before.backend.2.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).position := by
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan_authentication]
    exact RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.source_clock before.backend.2.2
      RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty rfl
  rw [← clock]
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.captured_build handle payload
    (RegistrationNativePlatformPublicAdapterSourceEvents.store before)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan before.backend.2.2)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationBirth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationBirth.callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationBirth.callback

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationBirth.captured' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationBirth.captured
