-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadAnswerSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalizeSide
/-! The complete read wrapper obtains its actual source opening, applies the policy and records the exact native optional reply. Only write-only pool transcript copies are projected; all private client state and future execution are retained. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize (Trace normalizeSide)
local notation "actualSide" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.side setup checks
  (RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential
    (PqxdhJointDhExtractFamily.actualExtract setup.hmac))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual read wrapper preserves its exact policy branch, optional reply, private client state and normalized source side. -/
theorem client_source_none (policy : Policy n source) (request : Request) (before : ClientState n source KemSK)
    (native : RegistrationNativeExperiment.State n KemSK source × P)
    (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State)
    (trace : Trace (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id normalizeSide <$>
      (simulateQ actualSide ((clientRead created credential policy none request).run before)).run
        ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project native, book), trace) =
      pure (if policy before.ledger.ledger.transcript (RegistrationNativeKemServerState.project native.1) request then
        ((none, { before with flag := true }), normalizeSide ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project native, book), trace))
      else
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request native.1,
          afterRead request (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request native.1) before),
          normalizeSide ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project native, book), trace))) := by
  rw [run_source actualSide created credential policy none request before
    ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project native, book), trace)]
  rw [RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual.get_side configuration created credential native book trace]
  simp only [pure_bind]
  by_cases stopped : policy before.ledger.ledger.transcript (RegistrationNativeKemServerState.project native.1) request = true
  case neg =>
    simpa only [stopped, Bool.false_eq_true, ite_false, bind_pure_comp, Functor.map_map, map_pure, Prod.map_def, id_eq] using
      congrArg (Functor.map (fun result => ((result.1, afterRead request result.1 before), result.2)))
        (answer_source configuration created credential request native book trace)
  case pos =>
    simp only [stopped, ite_true, map_pure, Prod.map_def, id_eq]


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The same complete read law holds for the projected service used by the whole-program source coupling. -/
theorem client_projected_source_none (policy : Policy n source) (request : Request) (before : ClientState n source KemSK)
    (native : RegistrationNativeExperiment.State n KemSK source × P)
    (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State)
    (trace : Trace (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.projectedSide
        configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
      ((clientRead created credential policy none request).run before)).run
        (normalizeSide ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project native, book), trace)) =
      pure (if policy before.ledger.ledger.transcript (RegistrationNativeKemServerState.project native.1) request then
        ((none, { before with flag := true }), normalizeSide ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project native, book), trace))
      else
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request native.1,
          afterRead request (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request native.1) before),
          normalizeSide ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project native, book), trace))) := by
  exact (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.side_program configuration created credential
    (PqxdhJointDhExtractFamily.actualExtract setup.hmac) ((clientRead created credential policy none request).run before)
      ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project native, book), trace)).symm.trans
        (client_source_none configuration created credential policy request before native book trace)

#guard_full_output_values client_source_none includes [run_source,
  RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual.get_side, answer_source]
#guard_full_output_values client_projected_source_none includes [
  RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.side_program, client_source_none]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.client_source_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.client_source_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.client_projected_source_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.client_projected_source_none
