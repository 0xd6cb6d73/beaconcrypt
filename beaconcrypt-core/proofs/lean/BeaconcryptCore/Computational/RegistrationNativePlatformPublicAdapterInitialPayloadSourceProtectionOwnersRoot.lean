-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint
/-! The actual joint root/source callback retains original generated-row ownership and scalar/prekey coherence. Its exact source support and core marginal are derived internally from the full joint execution, with no caller source equality or final owner invariant. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersRoot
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
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)

local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential

def Invariant (before : Joint) : Prop :=
  RegistrationNativePlatformOwnerInvariants.Holds setup before.1.1.1.1.1

/-- Each actual source/root query retains both native owner invariants in its same full operational poststate. -/
theorem query (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : Joint) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range selected)
    (prior : Invariant configuration created credential before)
    (supported : (reply, after) ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler
      configuration created credential correct selected).run before)) :
    Invariant configuration created credential after := by
  have paired := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support
    configuration created credential correct selected before after reply supported
  have projected : (reply, after.1.1.1.1) ∈ support
      ((fun result => (result.1, result.2.1.1.1)) <$>
        (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential selected).run before.1) := by
    rw [support_map]
    exact ⟨(reply, after.1), paired.1, rfl⟩
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.core_marginal] at projected
  exact RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersNative.core
    configuration created credential selected before.1.1.1.1 (reply, after.1.1.1.1) prior projected

/-- Arbitrary adaptive lower source/root work preserves both owner invariants on the same native/platform execution. -/
theorem program (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : Joint) (result : A × Joint) (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler
      configuration created credential correct) work).run before)) :
    Invariant configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (Invariant configuration created credential)
    (fun selected current held actual called => query configuration created credential correct selected current actual.2 actual.1 held called)
    work before prior result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersRoot.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersRoot.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersRoot.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersRoot.program
