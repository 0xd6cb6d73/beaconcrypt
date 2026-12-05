-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerViewToken
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconView
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationBirth
/-! Every actual Build result updates the client birth table from its own opening token and literal consumed session. Successful source tape capture fixes the same callback occurrence; failed Build leaves all previous source births and session metadata intact. No root equality selects a different token or authentication. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)

open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame (rootsOf)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan empty Origin)
local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential

/-- Every actual Build uses its opening token root and same consumed-session handle, through successful and refused paths. -/
theorem build_step (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (before after : Joint) (handle : Nat) (payload : Option (Slice U8))
    (reply : Option PqxdhServerRegistrationPublication.Response)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.build handle payload)))).run before)) :
    rootsOf configuration created credential after =
      buildUpdate handle reply (opening configuration created credential before)
        (rootsOf configuration created credential before) := by
  cases reply
  case some response =>
    obtain ⟨token, origin, found, root, installed, position, ⟨initial, hashed, kind⟩⟩ :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth.joint
        configuration created credential correct before after handle payload response supported
    have picked := (tokenRoot_source configuration created credential before handle).trans
      (congrArg (Option.map (fun actual : beaconcrypt_public_wrapper.server.RegistrationOutput =>
        actual.registration.agreement.root)) found)
    have called := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source
      configuration created credential (.inl (.inr (.build handle payload))) before.1 after.1 (some response)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support
        configuration created credential correct (.inl (.inr (.build handle payload))) before after (some response) supported).1
    have captured := RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationBirth.captured
      configuration created (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before.1)
      handle payload response
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1))
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1).backend called
    have capturedAt : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan after.1.2).builds
        origin.callback = some (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.capture handle
          (RegistrationNativePlatformPublicAdapterSourceEvents.store
            (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before.1))
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan before.1.2)) :=
      position.symm ▸ captured
    have fresh : info after.1.2 origin = ⟨.server, origin.birth.root, some handle⟩ := by
      simp only [info, kind, kindOf, capturedAt, Option.map_some,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.capture]
    simp only [buildUpdate, picked, Option.map_some]
    funext owner
    by_cases chosen : owner = .serverPeer response.keyId
    · subst owner
      simp only [rootsOf, roots, installed, Function.update_self, Option.map_some, fresh, root]
    · simp only [rootsOf, roots, installed, Function.update_of_ne chosen]
      cases selected : (scan before.1.2 empty).roots owner
      all_goals simp only [Option.map_none, Option.map_some]
      case some old =>
        exact congrArg some (RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.info_preserved
          configuration created credential correct (.inl (.inr (.build handle payload))) before after (some response)
          owner old selected supported)
  case none =>
    apply RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.roots_frame configuration created credential correct
      (.inl (.inr (.build handle payload))) before after none _ supported
    exact RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame.build_none
      configuration created credential correct before after handle payload empty supported

#guard_full_output_values build_step includes [
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth.joint,
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationBirth.captured,
  tokenRoot_source,
  RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.info_preserved,
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame.build_none]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.build_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.build_step
