-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsHandleIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomRoster
/-! The actual selected producer service retains all historical owner handles on every callback and adaptive continuation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState)
section Service
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platformOps : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "ServiceState" => (ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) × List Entry
local notation "Indexed" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)
local notation "selectedService" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service configuration created credential
  selected pairs publicKey challenge candidate
local notation "ClientSt" => ClientState n source KemSK
local notation "RecordSpec" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK)
  PqxdhDeploymentInterface.Mode.P

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every indexed callback of the producer monitor keeps the roster/pool alignment of its root-model state. -/
theorem service_handle_prefix (selectedAccept : Nat) (query : (Indexed).Domain) (before : ServiceState) (result : (Indexed).Range query × ServiceState)
    (called : result ∈ support ((selectedService selectedAccept query).run before)) :
    HandlePrefix before.1.1.1.1.1.beacons result.2.1.1.1.1.1.beacons := by
  have erased := RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.native_erase configuration created credential
    selected pairs publicKey challenge candidate selectedAccept (liftM ((Indexed).query query)) before
  simp only [simulateQ_spec_query] at erased
  have reached : (result.1, result.2.1.1) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
        selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query))
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query)).run before.1.1) := by
    rw [← erased, support_map]
    exact ⟨result, called, rfl⟩
  exact indexed_handle_prefix setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route
    configuration.agreement.representation created credential configuration.keyView configuration.sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query) query before.1.1 (result.1, result.2.1.1) reached

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
theorem service_program_handle_prefix {Value : Type} (selectedAccept : Nat) (work : OracleComp Indexed Value) (before : ServiceState)
    (result : Value × ServiceState)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept) work).run before)) :
    HandlePrefix before.1.1.1.1.1.beacons result.2.1.1.1.1.1.beacons :=
  OracleComp.simulateQ_run_preserves_inv_of_query (selectedService selectedAccept)
    (fun state => HandlePrefix before.1.1.1.1.1.beacons state.1.1.1.1.1.beacons)
    (fun query current held next reached => handles_trans _ _ _ held
      (service_handle_prefix configuration created credential selected pairs publicKey challenge candidate
        selectedAccept query current next reached)) work before (handles_refl _) result called

end Service
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.service_handle_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.service_handle_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.service_program_handle_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.service_program_handle_prefix
