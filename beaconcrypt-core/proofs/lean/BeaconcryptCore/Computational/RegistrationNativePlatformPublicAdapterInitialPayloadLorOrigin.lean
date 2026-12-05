-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProbability
/-! Origin hop of the initial-payload left-or-right bound. For each experiment bit, the probability that the actual ordinary root/material profile (`InitialPayloadLorSkeleton.ordinary`, the existing `InitialPayloadProfileCompiler.ordinaryProfile` with startup `ensureInit := pure true`, run from the caller's platform state with `n = B + F` initial-key slots) ends with the public changed-prekey origin exception on its frozen challenge target (`InitialPayloadOriginEvent.event` on the selected target) is at most the existing executable ordinary joint-identity origin family: the sum over the `C + 1` generated-index guesses of the `PqxdhJointIdentity` advantage of `RegistrationNativePlatformIdentityOriginBound.reduction` run against the compiled native adversary of that bit.

This discharges the `origin` hypothesis of `InitialPayloadLorSkeleton.lor_of_hops` with `Losses.origin := originAdvantage`, and `originLoss` is the resulting bit-averaged origin term of the final endpoint. The proof applies the existing original-source origin bound (`InitialPayloadOriginProbability.public_bound`: the public frozen-target exception is below the original changed-prekey event, which pays the joint-identity family with its generated-index loss) at `count := C` with `room := C ≤ C + 1`. The only premises are the short-signature rejection property of the configured Ed25519 verifier and the public resource budget of the adversary, both already premises of the existing origin bound; no cryptographic assumption, no game or execution equality and no residual probability is added. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorOrigin
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Spec)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (nativeAdversary)

variable {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable (identityIndex : Nat) (identifier : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp Spec A)
variable (budget : Budget) (previous : P)
variable (edFallback : PqxdhDynamicIdentityRouting.DynamicForgery) (ordinaryFallback : PqxdhJointIdentity.Forgery)

local notation "codec" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

/-- The per-bit origin family: the sum over the `C + 1` generated-index guesses of the joint-identity advantage of the existing ordinary origin reduction against the compiled native adversary of experiment bit `bit`. -/
noncomputable def originAdvantage (bit : Bool) : ℝ≥0∞ :=
  ∑ j : Fin (budget.create + 1), PqxdhJointIdentity.advantage setup.joint
    (RegistrationNativePlatformIdentityOriginBound.reduction (n := budget.cap 4 + budget.cap 5) setup checks
      RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route
      configuration.agreement.representation configuration.keyView configuration.sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) source (pure true) identityIndex identifier
      bounds .P (nativeAdversary bit adversary) (fun _ => false) previous budget.create edFallback ordinaryFallback j)

/-- The changed-prekey origin loss of the final endpoint, averaged over the experiment bit (`InitialPayloadLorSkeleton.originLoss` at `Losses.origin := originAdvantage`). -/
noncomputable def originLoss : ℝ≥0∞ :=
  2⁻¹ * ∑ bit : Bool,
    originAdvantage configuration identityIndex identifier bounds adversary budget previous edFallback ordinaryFallback bit

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Origin hop: on the actual ordinary profile of each experiment bit, the public changed-prekey exception on the frozen challenge target is bounded by the ordinary joint-identity origin family. -/
theorem origin_hop
    (shortRejects : ∀ (publicKey : PqxdhEd25519EufCma.Ed25519PublicKey) bytes,
      bytes.length < 64 → setup.source.crypto.verify publicKey.toList bytes = none)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary publication))
    (bit : Bool) :
    𝒟[RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.ordinary configuration identityIndex identifier bounds
        adversary budget previous bit
        (fun result => RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.event setup.source.crypto codec
          result.selected)] {true} ≤
      originAdvantage configuration identityIndex identifier bounds adversary budget previous edFallback ordinaryFallback bit := by
  have bound := RegistrationNativePlatformPublicAdapterInitialPayloadOriginProbability.public_bound (n := budget.cap 4 + budget.cap 5)
    setup checks RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) configuration.reservePackets
    source (pure true) identityIndex identifier bounds bit adversary shortRejects previous budget bounded budget.create
    (Nat.le_succ _) edFallback ordinaryFallback
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.ordinary
    RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.ordinaryProfile
  rw [StateT.run'_eq, ← prEvent_eq_evalDist_singleton, prEvent_map]
  exact bound

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorOrigin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorOrigin.originAdvantage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorOrigin.originAdvantage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorOrigin.originLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorOrigin.originLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorOrigin.origin_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorOrigin.origin_hop
