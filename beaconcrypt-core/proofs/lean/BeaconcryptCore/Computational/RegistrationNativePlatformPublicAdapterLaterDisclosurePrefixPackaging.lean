-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! This module packages the two proved archival prefix hops as the named prefix hypotheses of the later-disclosure skeleton. `prefixHyp` is a term of `Skeleton.PrefixHyp` at the Prefix LR intermediate game `mid` and its explicit loss `prefixLoss`, and `appPrefixHyp` is a term of `Skeleton.AppPrefixHyp` at the APP intermediate game `appMid` and its loss `appPrefixLoss`. Both are obtained directly from `prefix_hop` and `app_prefix_hop`, so Lean checks that the skeleton's prefix obligations match the proved hops definitionally. The only premises are the four resource and correctness facts that the prefix hops already take: the server constructor leaves, full source key-schedule correctness, functional decapsulation and the first-phase budget. Value guards record that each packaged term reaches its prefix hop. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefixPackaging
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)

variable {I KemSK P E R Error Value Out : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable [AdapterServerConstructorPrimitive.Standard]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (identityIndex : Nat) (serverKeyId : U64) (rng : R) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
variable (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
variable (bounded : ∀ publication,
  RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))

include objects correct functional bounded in
/-- The skeleton's LR prefix hypothesis holds at the Prefix intermediate game and loss: it is exactly `prefix_hop`. -/
theorem prefixHyp (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.PrefixHyp setup serverKeyId bounds budget
      configuration identityIndex rng first second previous filter guess
      (RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.mid configuration identityIndex serverKeyId bounds
        first second budget previous filter guess)
      (RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.prefixLoss configuration identityIndex serverKeyId
        bounds first second budget previous filter guess) :=
  fun target winning => RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.prefix_hop configuration
    identityIndex serverKeyId rng bounds first second budget previous objects correct functional bounded
    filter guess target winning

include objects correct functional bounded in
/-- The skeleton's APP prefix hypothesis holds at the Prefix APP intermediate game and loss: it is exactly `app_prefix_hop`. -/
theorem appPrefixHyp (claim : Value × Out → Option (Nat × Pqxdh.Bytes)) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.AppPrefixHyp setup serverKeyId bounds budget
      configuration identityIndex rng first second previous claim
      (RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.appMid configuration identityIndex serverKeyId bounds
        first second budget previous claim)
      (RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.appPrefixLoss configuration identityIndex serverKeyId
        bounds first second budget previous claim) :=
  fun target winning => RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.app_prefix_hop configuration
    identityIndex serverKeyId rng bounds first second budget previous objects correct functional bounded
    claim target winning

#guard_full_output_values prefixHyp includes [RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.prefix_hop]
#guard_full_output_values appPrefixHyp includes [RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.app_prefix_hop]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefixPackaging

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefixPackaging.prefixHyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefixPackaging.prefixHyp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefixPackaging.appPrefixHyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefixPackaging.appPrefixHyp
