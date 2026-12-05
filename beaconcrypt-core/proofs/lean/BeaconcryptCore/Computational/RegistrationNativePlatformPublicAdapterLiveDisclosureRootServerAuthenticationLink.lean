-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageClockBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep
/-! The exact consumed source Build handle chooses its original authentication receipt in the same joined execution. The source opening capture, full begin equation, actual physical birth and original root demand stay linked even when roots/candidates/public keys alias. No authentication is selected by comparing root bytes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationLink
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
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (empty)

/-- A successful actual joined Build records the same original handle/token/Auth at its literal opening and installs the same initializer; source fields and histories are obtained internally. -/
theorem built (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (before after : Joint) (handle : Nat) (payload : Option (Slice U8))
    (response : PqxdhServerRegistrationPublication.Response)
    (prior : RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Invariant configuration created credential before)
    (supported : (some response, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.build handle payload)))).run before)) :
    ∃ origin authentication initial hashed,
      (scan after.1.2 empty).roots = Function.update (scan before.1.2 empty).roots (.serverPeer response.keyId) (some origin) ∧
      origin.birth = .server initial hashed ∧
      (∃ control pin availability application,
        RegistrationAd.ServerAdmission control pin availability authentication.registration.agreement application initial) ∧
      origin.birth.root = authentication.registration.agreement.root ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) after.2.2 handle authentication ∧
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan after.1.2).builds origin.callback =
        some ⟨handle, some authentication.registration, some authentication⟩ := by
  have paired := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support configuration created credential correct
    (.inl (.inr (.build handle payload))) before after (some response) supported
  have called := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source configuration created credential
    (.inl (.inr (.build handle payload))) before.1 after.1 (some response) paired.1
  obtain ⟨token, origin, present, root, assigned, position, initial, hashed, kind, began⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationBirth.callback configuration created
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before.1)
      handle payload response
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1))
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1).backend empty called
  obtain ⟨authentication, recorded, equal⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.lookup
    configuration created credential before.1 RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty prior.1.2 handle token present
  obtain ⟨accepted, birth, receipt, reached, matched, ordinal, command, frontier⟩ := prior.2 handle authentication recorded
  have extended := RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.query_prefix configuration created credential correct
    (.inl (.inr (.build handle payload))) before after (some response) supported
  refine ⟨origin, authentication, initial, hashed, assigned, kind, ?_,
    root.trans (congrArg (fun registration : peer.ConsumedRegistration => registration.agreement.root) equal.symm),
    ⟨accepted, birth, receipt, RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.retained extended receipt.root reached,
      matched, ordinal, command, frontier⟩, ?_⟩
  · simpa only [equal] using began
  · have captured := RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationBirth.captured configuration created
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before.1)
      handle payload response
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1))
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1).backend called
    rw [position]
    change (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan after.1.2).builds _ =
      some ⟨handle, ((RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before.1).tokens handle).map (·.registration),
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan before.1.2).authentication.tokens handle⟩ at captured
    have auth : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan before.1.2).authentication.tokens handle = some authentication := by
      rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan_authentication]
      exact recorded
    simp only [present, Option.map_some, auth, ← equal] at captured
    exact captured

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationLink

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationLink.built' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationLink.built
