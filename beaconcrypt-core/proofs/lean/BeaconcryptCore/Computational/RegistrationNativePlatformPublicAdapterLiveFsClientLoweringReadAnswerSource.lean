-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadPlain
/-! Every actual template answer is the exact native optional getter after erasing only write-only pool transcript copies. Query classification is discharged internally; no caller read equation, phase or success condition is required. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead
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

open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize (Trace normalizeSide)
local notation "actualSide" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.side setup checks
  (RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential
    (PqxdhJointDhExtractFamily.actualExtract setup.hmac))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete answer returns the exact native optional secret and unchanged projected side on every request. -/
theorem answer_source (request : Request) (native : RegistrationNativeExperiment.State n KemSK source × P)
    (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State)
    (trace : Trace (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id normalizeSide <$>
      (simulateQ actualSide (answer created credential none request (RegistrationNativeKemServerState.project native.1))).run
        ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project native, book), trace) =
      pure (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request native.1,
        normalizeSide ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project native, book), trace)) := by
  rcases Classical.em (∀ index, request ≠ .beacon index .kem) with notKem | kem
  case inl =>
    simpa only [map_pure, Prod.map_def, id_eq] using
      congrArg (Functor.map (Prod.map id normalizeSide))
        (plain_answer_source actualSide created credential none request native.1
          ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project native, book), trace) notKem)
  case inr =>
    obtain ⟨index, same⟩ := not_forall_not.mp kem
    subst request
    exact kem_answer_source configuration created credential index native book trace

#guard_full_output_values answer_source includes [plain_answer_source, kem_answer_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer_source
