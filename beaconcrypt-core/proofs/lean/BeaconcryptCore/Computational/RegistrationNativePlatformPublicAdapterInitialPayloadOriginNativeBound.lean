-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformIdentityChangedBound
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile
/-! The literal initial-payload native client, including both challenge alternatives and private Finish applications, has the existing ordinary joint-identity source-origin bound. The two unavailable ordinary secrecy classes are zeroed internally. The event remains the original real-source changed-prekey event; connecting the frozen public target exception is a separate trace obligation. -/
open OracleComp OracleSpec CoreModels Aeneas beaconcrypt_core
open Aeneas.Std hiding namespace core alloc
open RustM
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginNativeBound
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
variable [primitives : AdapterSealPrimitive.Operations]
variable {n : Nat} {I KemSK P E A : Type} {base : OracleSpec I}
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
variable (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (reserveRegistration reservePeer : StateT P ProbComp Bool)
variable (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (nativeAdversary)
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire

omit primitives in
/-- All fourteen original resource coordinates are derived from the actual initial client; ordinary test/fresh are unused. -/
theorem bounded (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public → OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (budget : PqxdhDeploymentInterface.Budget)
    (admitted : ∀ publication, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary publication)) :
    ∀ publication, RegistrationNativeInterface.Respects
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.budget budget) (nativeAdversary bit adversary publication) := by
  intro publication kind
  simpa only [nativeAdversary, isQueryBoundP_map_iff] using
    RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.native budget bit (adversary publication) (admitted publication) {} kind

/-- The complete original initialized initial-payload native client pays the existing generated-index joint-identity family once, without a field or report-position factor. -/
theorem source_bound (source : RegistrationNativeMldsa.Source) (ensureInit : StateT Unit ProbComp Bool)
    (identityIndex : Nat) (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public → OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (previous : P) (budget : PqxdhDeploymentInterface.Budget)
    (admitted : ∀ publication, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary publication))
    (count : Nat) (room : budget.create ≤ count + 1)
    (fallback : PqxdhDynamicIdentityRouting.DynamicForgery) (ordinaryFallback : PqxdhJointIdentity.Forgery) :
    Pr{let result ← ((RegistrationNativePlatformOrdinaryExperiment.profile (n := n) setup checks wire route representation source ensureInit identityIndex serverKeyId
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds .P (nativeAdversary bit adversary)
      (RegistrationNativeIdentityOriginEvents.event setup.joint canonical)).run previous)}[result.1 = true] ≤
      ∑ target : Fin (count + 1), PqxdhJointIdentity.advantage setup.joint
        (RegistrationNativePlatformIdentityOriginBound.reduction (n := n) setup checks wire route representation view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer source ensureInit identityIndex serverKeyId bounds .P
          (nativeAdversary bit adversary) (fun _ => false) previous count fallback ordinaryFallback target) :=
  RegistrationNativePlatformIdentityChangedBound.changed_prekey_bound setup checks wire route representation view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer source ensureInit identityIndex serverKeyId bounds .P
    (nativeAdversary bit adversary) previous (RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.budget budget)
    (bounded bit adversary budget admitted) count room fallback ordinaryFallback

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginNativeBound.bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginNativeBound.bounded
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginNativeBound.source_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginNativeBound.source_bound
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginNativeBound
