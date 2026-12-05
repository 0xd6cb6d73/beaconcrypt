-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEligibility
/-! The requested centered guessing experiment executes the actual initialized public adapter. Eligibility comes from its internally frozen pre-Build event and is retained after terminal failure/divergence; the legitimate application observer remains private. No confidentiality bound is exported here. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadExperiment
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadRuntime (Private)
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
variable (identityIndex :Nat) (identifier :U64) (rng :R)
variable (adversary :RegistrationNativeExperiment.Public→OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
variable (guess :RegistrationNativeExperiment.Public→A→Bool)

local notation "codec"=>RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

noncomputable def eligibleGame :StateT P ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterInitialPayloadExecution.sampledProfile (n:=n) configuration
    identityIndex identifier rng adversary (fun _ _ output=>
      RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible setup.source.crypto codec output.2.2.2)

noncomputable def guessingGame :StateT P ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterInitialPayloadExecution.sampledProfile (n:=n) configuration
    identityIndex identifier rng adversary (fun publication bit output=>
      RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligibleCorrect setup.source.crypto codec
        (guess publication) bit output.2.2.2 output.1)

/-- This is the unconditioned centered eligibility-weighted guessing advantage requested by I1; source failure does not erase eligibility. -/
noncomputable def advantage (previous :P) :ℝ≥0∞ :=
  ENNReal.ofReal |(𝒟[(guessingGame (n:=n) configuration identityIndex identifier rng adversary guess).run' previous] {true}).toReal-
    (1/2:ℝ)*(𝒟[(eligibleGame (n:=n) configuration identityIndex identifier rng adversary).run' previous] {true}).toReal|

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadExperiment
