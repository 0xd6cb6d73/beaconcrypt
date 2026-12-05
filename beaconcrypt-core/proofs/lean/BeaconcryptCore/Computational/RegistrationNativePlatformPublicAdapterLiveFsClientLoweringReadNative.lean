-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize
/-! A real template KEM read returns the exact native optional secret. Its only extra effect is the write-only reveal transcript, erased explicitly in the complete private state; keys, native/platform, Book and collector remain exact. -/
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

open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize (Trace normalizeSide normalizeRoot)
local notation "actualSide" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.side setup checks
  (RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential
    (PqxdhJointDhExtractFamily.actualExtract setup.hmac))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual KEM answer has the exact native optional reply and unchanged projected side, even for absent owners, erased phases or missing pool rows. -/
theorem kem_answer_source (index : Nat) (native : RegistrationNativeExperiment.State n KemSK source × P)
    (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State)
    (trace : Trace (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id normalizeSide <$>
      (simulateQ actualSide (answer created credential none (.beacon index .kem)
        (RegistrationNativeKemServerState.project native.1))).run
          ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project native, book), trace) =
      pure (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential (.beacon index .kem) native.1,
        normalizeSide ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project native, book), trace)) := by
  cases found : native.1.beacons[index]? with
  | none =>
    simp only [answer, RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.mask,
      RegistrationNativeKemServerState.ofNative, found, simulateQ_pure, StateT.run_pure, map_pure,
      Prod.map_def, id_eq, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read, Option.bind_none]
  | some owner =>
    cases live : RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive owner
    case true =>
      simp only [answer, RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.mask,
        RegistrationNativeKemServerState.ofNative, found, live, ite_true]
      simp only [revealKem, reduceCtorEq, ite_false, simulateQ_map, simulateQ_spec_query, StateT.run_map, Functor.map_map]
      rw [RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual.reveal_side configuration created credential
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project native) book trace owner.kemHandle]
      simp only [map_pure, Prod.map_def, id_eq,
        RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read, found, Option.bind_some,
        RegistrationNativePlatformPublicAdapterLiveFsKemInterface.phaseSecret_kem, live, ite_true,
        normalizeSide, normalizeRoot, RegistrationNativePlatformPublicAdapterLiveFsKemSource.normalize,
        RegistrationNativePlatformPublicAdapterArchivalKemNative.project, PqxdhLiveKemBirth.record,
        Option.map_map, Function.comp_def]
    case false =>
      simp only [answer, RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.mask,
        RegistrationNativeKemServerState.ofNative, found, live, Bool.false_eq_true, ite_false,
        simulateQ_pure, StateT.run_pure, map_pure, Prod.map_def, id_eq,
        RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read, Option.bind_some,
        RegistrationNativePlatformPublicAdapterLiveFsKemInterface.phaseSecret_kem]

#guard_full_output_values kem_answer_source includes [RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual.reveal_side]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.kem_answer_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.kem_answer_source
