-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton
/-! Material hop of the initial-payload left-or-right bound. For each experiment bit, each accept-ordinal/Beacon-owner target `t` and each event side `w`, the Boolean distance between the actual ordinary root/material profile (`InitialPayloadLorSkeleton.ordinary`, the existing `InitialPayloadProfileCompiler.ordinaryProfile` with startup `ensureInit := pure true`, run from the caller's platform state with `n = B + F` initial-key slots) and the existing opaque hidden material game at that target (`InitialPayloadLorSkeleton.hidden`, accept ordinal `t.1`, created owner `t.2`), both observed through the per-target event `InitialPayloadLorPick.targetEvent`, is at most the existing material loss at that target: the related-family/key-schedule loss and the one IND-CCA plus KEM-correctness loss (`InitialPayloadMaterialComparison.initialLoss` and `kemLoss`), plus the one initialized-recovery loss (`InitialPayloadMaterialComparison.recoveryLoss`).

This discharges the `material` hypothesis of `InitialPayloadLorSkeleton.lor_of_hops` with `Losses.material := materialLoss`. The proof first identifies the Skeleton's ordinary profile with the existing comparison game `InitialPayloadMaterialComparison.actual` at the configuration's converted identity (`ord_actual`, a definitional equality: `StateT.run'` is the first projection of `StateT.run`, and the comparison's record decision only reads the public result), and then applies the existing comparison theorem `InitialPayloadMaterialComparison.source_distance` at `selected := t.2` and `selectedAccept := t.1`. Its premises are the full-secret-input source correctness of the configured key schedule, the functional decapsulation of the configured KEM, an arbitrary fixed ML-KEM shared-secret value (the loss does not depend on it) and the public resource budget of the adversary, all already premises of the existing comparison; no cryptographic assumption, no game or execution equality and no residual probability is added. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaterial
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Spec)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target)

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
variable (guess : RegistrationNativeExperiment.Public → A → Bool)
variable (budget : Budget) (previous : P)

local notation "EV" => RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent setup.source.crypto
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) guess budget

/-- The material loss at experiment bit `bit`, target `t` and event side `w`: the existing related-family/key-schedule and IND-CCA/KEM-correctness losses of the material comparison at selected owner `t.2` and accept ordinal `t.1`, observed through the per-target event, plus its initialized-recovery loss. -/
noncomputable def materialLoss (bit : Bool) (t : Target budget) (w : Bool) : ℝ≥0∞ :=
  ENNReal.ofReal
      (RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.initialLoss setup checks
          RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route source (pure true)
          identityIndex identifier t.1.val configuration.keyView configuration.sealFailure
          (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
          configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
          (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
          (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) bounds bit adversary (EV t w bit)
          budget t.2 previous +
        RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.kemLoss setup checks
          RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route source (pure true)
          identityIndex identifier t.1.val configuration.keyView configuration.sealFailure
          (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
          configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
          (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
          (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) bounds bit adversary (EV t w bit)
          budget t.2 previous) +
    RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.recoveryLoss setup checks
      RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route source (pure true)
      identityIndex identifier t.1.val configuration.keyView configuration.sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) bounds bit adversary budget t.2 previous

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The Skeleton's ordinary profile is, definitionally, the actual side of the existing material comparison at the configuration's converted identity. -/
theorem ord_actual (bit : Bool) (event : PublicResult A → Bool) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.ordinary configuration identityIndex identifier bounds
        adversary budget previous bit event =
      RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.actual setup checks
        RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route source (pure true)
        identityIndex identifier configuration.keyView configuration.sealFailure
        (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
        configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
        (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
        (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) bounds bit adversary event
        configuration.agreement.representation budget previous :=
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Material hop: for every experiment bit, target and event side, the actual ordinary profile and the opaque hidden game at that target are within the material loss on the per-target event. -/
theorem material_hop
    (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary publication)) :
    ∀ bit t w,
      ENNReal.ofReal ((RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.ordinary configuration identityIndex
          identifier bounds adversary budget previous bit (EV t w bit)).boolDistance
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.hidden configuration identityIndex identifier bounds
          adversary budget previous bit t (EV t w bit))) ≤
        materialLoss configuration identityIndex identifier bounds adversary guess budget previous bit t w := by
  intro bit t w
  rw [ord_actual]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.source_distance setup checks
    RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route source (pure true)
    identityIndex identifier t.1.val configuration.keyView configuration.sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) bounds bit adversary (EV t w bit)
    configuration.agreement.representation correct functional budget bounded t.2 previous candidate

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaterial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaterial.materialLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaterial.materialLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaterial.ord_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaterial.ord_actual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaterial.material_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaterial.material_hop
