-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerViewBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins
/-! The opening token read and newly installed Server birth retain the same honest root-service receipt under the original maintained source invariant. Origins are reconciled by the literal peer-slot assignment, never by equal root bytes. -/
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

open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan empty Origin)
local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential

/-- Actual opening-token roots and installed births share the same retained honest root occurrence of the consumed session. -/
theorem build_receipt (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (before after : Joint) (handle : Nat) (payload : Option (Slice U8))
    (response : PqxdhServerRegistrationPublication.Response)
    (valid : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.Valid configuration created credential before)
    (supported : (some response, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.build handle payload)))).run before)) :
    ∃ origin authentication,
      (scan after.1.2 empty).roots (.serverPeer response.keyId) = some origin ∧
      tokenRoot (opening configuration created credential before) handle = some origin.birth.root ∧
      origin.birth.root = authentication.registration.agreement.root ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) after.2.2 handle authentication ∧
      origin.callback = (scan before.1.2 empty).position + 1 := by
  obtain ⟨origin, authentication, selected, root, linked, position, _kind⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth.built configuration created credential correct
      before after handle payload response valid.1.1 supported
  obtain ⟨token, actual, found, actualRoot, installed, _position, _kind⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth.joint
      configuration created credential correct before after handle payload response supported
  have same : origin = actual := Option.some.inj (selected.symm.trans
    ((congrFun installed (.serverPeer response.keyId)).trans (Function.update_self _ _ _)))
  cases same
  refine ⟨origin, authentication, selected, ?_, root, linked, position⟩
  exact (tokenRoot_source configuration created credential before handle).trans
    ((congrArg (Option.map (fun token : beaconcrypt_public_wrapper.server.RegistrationOutput =>
      token.registration.agreement.root)) found).trans (congrArg some actualRoot.symm))

#guard_full_output_values build_receipt includes [
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth.built,
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth.joint,
  tokenRoot_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.build_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.build_receipt
