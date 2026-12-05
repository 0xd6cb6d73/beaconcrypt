-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNative
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The live client reads a Server birth root from the actual consumed registration token present at the Build opening. The masked native session projection is exact for this field and uses no KEM pool or inverse of a later kernel. Source correspondence is derived from the maintained original SDK carrier. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView
section Pure
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source}
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (ClientRoots)

/-- Read the literal token root from the opening successful-session list. -/
def tokenRoot (opening : RegistrationNativeKemServerState.State n mlSource) (handle : Nat) : Option ratchet.RatchetChain :=
  (opening.server.sessions[handle]?).join.map (fun token => token.agreement.root)

/-- Only successful Build replies update the peer born at this callback, with its actual consumed session. -/
noncomputable def buildUpdate (handle : Nat) (reply : Option PqxdhServerRegistrationPublication.Response)
    (opening : RegistrationNativeKemServerState.State n mlSource) (roots : ClientRoots) : ClientRoots :=
  match reply with
  | none => roots
  | some response => Function.update roots (.serverPeer response.keyId)
      ((tokenRoot opening handle).map fun root => ⟨.server, root, some handle⟩)
end Pure

section Reads
variable {n : Nat} {KemSK : Type} {mlSource : RegistrationNativeMldsa.Source}
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential mlSource)

/-- The direct token projection is exactly the advertised native field read on the masked client. -/
theorem tokenRoot_read (opening : RegistrationNativeKemServerState.State n mlSource) (handle : Nat) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential (.tokenRoot handle)
      (RegistrationNativeKemServerState.toNative opening (PqxdhLiveKemBirth.empty : PqxdhLiveKemBirth.Pool KemSK)) =
      (tokenRoot opening handle).map (fun root =>
        (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret.chain root :
          RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret mlSource KemSK)) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
    RegistrationNativeKemServerState.toNative, tokenRoot, Option.map_map, Function.comp_def]
/-- The same masked projection retains the literal native token read, with no KEM-pool query or supplied read law. -/
theorem tokenRoot_masked (native : RegistrationNativeExperiment.State n KemSK mlSource) (handle : Nat) :
    (tokenRoot (RegistrationNativeKemServerState.project native) handle).map (fun root =>
      (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret.chain root :
        RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret mlSource KemSK)) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential (.tokenRoot handle) native := by
  rw [← tokenRoot_read (KemSK := KemSK) created credential (RegistrationNativeKemServerState.project native) handle]
  exact RegistrationNativePlatformPublicAdapterLiveFsKemInterface.read_masked created credential
    (.tokenRoot handle) native (fun _ impossible => nomatch impossible)
end Reads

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

local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential

/-- This is the same masked client exposed by the existing source get route at callback opening. -/
noncomputable def opening (before : Joint) : RegistrationNativeKemServerState.State n source :=
  RegistrationNativeKemServerState.project before.1.1.1.1.1

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The masked opening root is the actual source token field at the same successful-session handle. -/
theorem tokenRoot_source (before : Joint) (handle : Nat) :
    tokenRoot (opening configuration created credential before) handle =
      ((RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before.1)).tokens handle).map
          (fun token => token.registration.agreement.root) := by
  exact (RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.token_projection
    configuration.view configuration.views setup.joint created credential
    before.1.1.1.1 before.1.1.2.base handle (fun token => token.agreement.root)).symm

#guard_full_output_values tokenRoot_source includes [
  RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.token_projection]
#guard_full_output_values tokenRoot_masked includes [
  RegistrationNativePlatformPublicAdapterLiveFsKemInterface.read_masked]
#guard_full_output_values buildUpdate includes [tokenRoot]
#guard_full_output_values tokenRoot excludes [
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins.lookup,
  RawCtxSourceChainHandles.chainOf]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.buildUpdate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.buildUpdate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot_read

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.opening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.opening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot_source
