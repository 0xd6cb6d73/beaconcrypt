-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProbability
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceHonestRecipient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceInitialTarget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentityExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthExecution
/-! The actual initialized public-source initial-payload experiment pays the existing ordinary joint-identity origin family for its public frozen-target changed-prekey exception. Public eligibility and all later source failures retain their original semantics. Source/native profile transport and the public exception probability are derived from actual source compilers; no caller game equality or origin premise is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginSourceBound
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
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



variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)


local notation "wire" => RegistrationNativeConcreteCodec.wire
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire

variable (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
local notation "codec" => RegistrationNativeWire.ledgerCodec canonical

include objects serverEd in
/-- The public changed-prekey exception on the actual initialized source profile is bounded before any KDF replacement, including failed Build and later abort outcomes. -/
theorem public_bound
    (shortRejects : ∀ (publicKey : PqxdhEd25519EufCma.Ed25519PublicKey) bytes,
      bytes.length < 64 → setup.source.crypto.verify publicKey.toList bytes = none)
    (previous : P) (budget : PqxdhDeploymentInterface.Budget)
    (admitted : ∀ publication, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary publication))
    (count : Nat) (room : budget.create ≤ count + 1)
    (fallback : PqxdhDynamicIdentityRouting.DynamicForgery) (ordinaryFallback : PqxdhJointIdentity.Forgery) :
    Pr{let result ← ((RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.profile (n := n)
      configuration identityIndex identifier rng bit adversary
        (fun observed => RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.event setup.source.crypto codec observed.selected)
        (fun _ selected _ => RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.event setup.source.crypto codec selected)).run previous)}[result.1 = true] ≤
      ∑ target : Fin (count + 1), PqxdhJointIdentity.advantage setup.joint
        (RegistrationNativePlatformIdentityOriginBound.reduction (n := n) setup checks wire RegistrationNativePlatformPublicAdapterRouting.route
          configuration.agreement.representation configuration.keyView configuration.sealFailure
          (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
          configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
          (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
          (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) source ensureInit identityIndex identifier bounds .P
          (RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.nativeAdversary bit adversary)
          (fun _ => false) previous count fallback ordinaryFallback target) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.source_ordinary
    configuration objects ensureInit serverEd identityIndex identifier rng bounds bit adversary]
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.ordinaryProfile
  exact RegistrationNativePlatformPublicAdapterInitialPayloadOriginProbability.public_bound
    setup checks RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) configuration.reservePackets
    source ensureInit identityIndex identifier bounds bit adversary shortRejects previous budget admitted count room fallback ordinaryFallback

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginSourceBound.public_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginSourceBound.public_bound
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginSourceBound
