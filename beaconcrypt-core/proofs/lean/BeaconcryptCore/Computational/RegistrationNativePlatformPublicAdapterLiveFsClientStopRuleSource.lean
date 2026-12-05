-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRuleNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws
/-! The configured record source computes precisely the executable client policy under its original maintained alignment invariant. No source-read or whole-run equality is a caller premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule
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

variable {budget : PqxdhDeploymentInterface.Budget}

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The original record-model trigger is the client policy at its actual masked opening state. -/
theorem triggered_client (σ : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) configuration created credential)
    (inv : RegistrationNativePlatformPublicAdapterLiveFsStopLaws.Inv configuration created credential before)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) :
    RegistrationNativePlatformPublicAdapterLiveFsStopHandler.triggered configuration created credential σ before request =
      clientStop created credential σ before.1.ledger.transcript
        (RegistrationNativeKemServerState.project
          (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.nativeOf configuration created credential before.2)) request := by
  exact native_trigger created credential σ before.1.ledger.transcript
    (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.nativeOf configuration created credential before.2) inv.2.1.1 request

#guard_full_output_values triggered_client includes [native_trigger]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.triggered_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.triggered_client
