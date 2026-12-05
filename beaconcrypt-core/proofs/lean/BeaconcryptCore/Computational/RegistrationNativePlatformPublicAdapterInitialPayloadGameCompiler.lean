-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEvents
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadExperiment
/-! The exact centered initial-payload experiment compiles to the established ordinary root/material profile. Its uniform challenge bit stays experiment-owned and external to the source query budget; source failure keeps the public eligibility receipt and the default guess. No ideal-view equality or confidentiality conclusion is assumed here. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadGameCompiler
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Spec)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult)
open RegistrationNativePlatformPublicAdapterInitialPayloadEvents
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
variable (identityIndex : Nat) (identifier : U64) (rng : R)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp Spec A)
variable (guess : RegistrationNativeExperiment.Public → A → Bool)
local notation "codec" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

/-- Every source outcome has the exact public eligibility event before the initialized compiler is applied. -/
theorem fixed_eligibility (bit : Bool) :
    RegistrationNativePlatformPublicAdapterInitialPayloadExecution.profile (n := n) configuration identityIndex identifier rng bit adversary
      (fun _ output => RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible setup.source.crypto codec output.2.2.2) =
    RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.profile (n := n) configuration identityIndex identifier rng bit adversary
      (eligibilityEvent setup.source.crypto codec) (eligibilityFailure setup.source.crypto codec) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.profile
  apply congrArg (RegistrationNativePlatformPublicAdapterInitialPayloadExecution.profile (n := n) configuration identityIndex identifier rng bit adversary)
  funext publication output
  exact (observe_eligible setup.source.crypto codec publication output.1 output.2.2.2).symm

/-- The winning observation preserves the actual public guess and the same failure/default-guess branch. -/
theorem fixed_guessing (bit : Bool) :
    RegistrationNativePlatformPublicAdapterInitialPayloadExecution.profile (n := n) configuration identityIndex identifier rng bit adversary
      (fun publication output => RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligibleCorrect setup.source.crypto codec
        (guess publication) bit output.2.2.2 output.1) =
    RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.profile (n := n) configuration identityIndex identifier rng bit adversary
      (guessingEvent setup.source.crypto codec guess bit) (guessingFailure setup.source.crypto codec bit) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.profile
  apply congrArg (RegistrationNativePlatformPublicAdapterInitialPayloadExecution.profile (n := n) configuration identityIndex identifier rng bit adversary)
  funext publication output
  exact (observe_guessing setup.source.crypto codec guess bit publication output.1 output.2.2.2).symm

variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (bounds : PqxdhDeploymentInterface.FreshBounds)

noncomputable def sampled (event : Bool → PublicResult A → Bool) : StateT P ProbComp Bool := fun previous => do
  let bit ← $ᵗ Bool
  RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.ordinaryProfile (n := n) configuration ensureInit
    identityIndex identifier bounds bit adversary (event bit) previous

include objects serverEd in
/-- The exact original sampled eligibility game reaches the ordinary source profile, keeping the experiment-owned bit outside source queries. -/
theorem eligible_ordinary :
    RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame (n := n) configuration identityIndex identifier rng adversary =
      sampled (n := n) configuration identityIndex identifier adversary ensureInit bounds
        (fun _ => eligibilityEvent setup.source.crypto codec) := by
  funext previous
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame
    RegistrationNativePlatformPublicAdapterInitialPayloadExecution.sampledProfile sampled
  apply bind_congr
  intro bit
  have same := (fixed_eligibility (n := n) configuration identityIndex identifier rng adversary bit).trans
    (RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.source_ordinary (n := n) configuration objects ensureInit serverEd
      identityIndex identifier rng bounds bit adversary (eligibilityEvent setup.source.crypto codec) (eligibilityFailure setup.source.crypto codec))
  exact congrFun same previous

include objects serverEd in
/-- The exact original sampled winning game reaches the same ordinary source profile with its centered-event semantics unchanged. -/
theorem guessing_ordinary :
    RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.guessingGame (n := n) configuration identityIndex identifier rng adversary guess =
      sampled (n := n) configuration identityIndex identifier adversary ensureInit bounds
        (fun bit => guessingEvent setup.source.crypto codec guess bit) := by
  funext previous
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.guessingGame
    RegistrationNativePlatformPublicAdapterInitialPayloadExecution.sampledProfile sampled
  apply bind_congr
  intro bit
  have same := (fixed_guessing (n := n) configuration identityIndex identifier rng adversary guess bit).trans
    (RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.source_ordinary (n := n) configuration objects ensureInit serverEd
      identityIndex identifier rng bounds bit adversary (guessingEvent setup.source.crypto codec guess bit) (guessingFailure setup.source.crypto codec bit))
  exact congrFun same previous

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadGameCompiler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadGameCompiler.fixed_eligibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadGameCompiler.fixed_eligibility

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadGameCompiler.fixed_guessing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadGameCompiler.fixed_guessing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadGameCompiler.eligible_ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadGameCompiler.eligible_ordinary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadGameCompiler.guessing_ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadGameCompiler.guessing_ordinary
