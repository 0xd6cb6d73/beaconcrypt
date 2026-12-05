-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsHandleLive
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsServiceTerminal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandlesLive
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomGenericCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomRoster
/-! The actual tagged Word layer retains old owner handles and consumed positions while preserving the historical pool alignment. Its view captures the exact old Beacon roster, despite masking Server secrets. -/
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

open RegistrationNativeSecretWordLifecycleOwnerPhase (NativeDone)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec sourceView lower)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT ObsT tagView)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (TagSpec report tokenUpdate forget)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom (wordTG wrapperP)
variable (selectedAccept : Nat) (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
local notation "Tagged" => ServiceState × (Nat → Option PqxdhCorrelatedExtractFamily.Message)
local notation "Trace" => (fun state : ServiceState => Prod.snd (Prod.snd (Prod.fst (Prod.fst (Prod.fst state)))))
local notation "taggedWord" => wordTG (selectedService selectedAccept) Trace created credential policy
local notation "wrappedWord" => wrapperP (selectedService selectedAccept) Trace
local notation "ViewSpec" => VSpec RootT ObsT source KemSK
local notation "TaggedSpec" => TagSpec (n := n) (source := source) (KemSK := KemSK)

omit material platformOps ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
  originalGenerators originalCrypto originalLocal originalContainers in
private def BeforeFrame (owners : RegistrationNativeBeaconFrontend.State source) (state : Tagged) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.RootValid pairs state.1.1.1 ∧
    HandlePrefix owners state.1.1.1.1.1.1.beacons ∧
    ∀ index, NativeDone index owners → NativeDone index state.1.1.1.1.1.1.beacons

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem wrapped_frame (owners : RegistrationNativeBeaconFrontend.State source)
    (query : (TaggedSpec).Domain) (before : Tagged) (result : (TaggedSpec).Range query × Tagged)
    (prior : BeforeFrame pairs owners before) (called : result ∈ support ((wrappedWord query).run before)) :
    BeforeFrame pairs owners result.2 := by
  change result ∈ support ((fun z => ((z.1, report (Trace before.1) (Trace z.2)),
    (z.2, tokenUpdate query z.1 (report (Trace before.1) (Trace z.2)) before.2))) <$>
      ((selectedService selectedAccept) query).run before.1) at called
  obtain ⟨plain, reached, rfl⟩ := mem_support_map_peel _ _ called
  refine ⟨RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.service_handles configuration created credential
    selected pairs publicKey challenge candidate selectedAccept query before.1 plain prior.1 reached,
    handles_trans _ _ _ prior.2.1 (service_handle_prefix configuration created credential
      selected pairs publicKey challenge candidate selectedAccept query before.1 plain reached), ?_⟩
  intro index consumed
  exact service_done configuration created credential selected pairs publicKey challenge candidate
    index selectedAccept query before.1 plain (prior.2.2 index consumed) reached

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem wrapped_program_frame {Value : Type} (owners : RegistrationNativeBeaconFrontend.State source)
    (work : OracleComp TaggedSpec Value) (before : Tagged) (result : Value × Tagged)
    (prior : BeforeFrame pairs owners before) (called : result ∈ support ((simulateQ wrappedWord work).run before)) :
    BeforeFrame pairs owners result.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query wrappedWord (BeforeFrame pairs owners)
    (fun query state held next reached => wrapped_frame configuration created credential selected pairs publicKey challenge candidate
      selectedAccept owners query state next held reached) work before prior result called

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual view, Low callback, live read and pool reveal retains earlier handles and consumed owners. -/
theorem tagged_word_frame (query : (ViewSpec).Domain) (before : Tagged) (result : (ViewSpec).Range query × Tagged)
    (valid : RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.RootValid pairs before.1.1.1)
    (called : result ∈ support ((taggedWord query).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.RootValid pairs result.2.1.1.1 ∧
      HandlePrefix before.1.1.1.1.1.1.beacons result.2.1.1.1.1.1.1.beacons ∧
      ∀ index, NativeDone index before.1.1.1.1.1.1.beacons → NativeDone index result.2.1.1.1.1.1.1.beacons := by
  have prior : BeforeFrame pairs before.1.1.1.1.1.1.beacons before := ⟨valid, handles_refl _, fun _ held => held⟩
  cases query with
  | view =>
    simp only [wordTG, StateT.run] at called
    obtain ⟨actual, reached, rfl⟩ := mem_support_map_peel _ _ called
    exact wrapped_program_frame configuration created credential selected pairs publicKey challenge candidate
      selectedAccept _ _ before actual prior reached
  | low ordinal low =>
    simp only [wordTG, StateT.run] at called
    obtain ⟨actual, reached, rfl⟩ := mem_support_map_peel _ _ called
    exact wrapped_frame configuration created credential selected pairs publicKey challenge candidate
      selectedAccept _ (.inl (.inl (ordinal, low))) before actual prior reached
  | read transcript request =>
    exact wrapped_program_frame configuration created credential selected pairs publicKey challenge candidate
      selectedAccept _ _ before result prior called
  | kem handle =>
    exact wrapped_program_frame configuration created credential selected pairs publicKey challenge candidate
      selectedAccept _ _ before result prior called

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual view returns the same Beacon roster that exists before and after its native Get. -/
theorem tagged_view_roster (before : Tagged) (result : (ViewSpec).Range .view × Tagged)
    (called : result ∈ support ((taggedWord .view).run before)) :
    result.1.roster = RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster before.1.1.1.1.1.1.beacons ∧
      result.2.1.1.1.1.1.1.beacons = before.1.1.1.1.1.1.beacons := by
  have opened := RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow.get_source configuration created credential
    selected pairs publicKey challenge candidate selectedAccept before.1
  simp only [wordTG, lower, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient,
    simulateQ_map, simulateQ_spec_query, forget] at called
  change result ∈ support ((fun point : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View ratchet.RatchetChain × Tagged =>
    (tagView point.2.2 point.1, point.2)) <$>
      ((sourceView <$> (Prod.fst <$> (wrappedWord (.inl (.inr (.inl ())))))).run before)) at called
  rw [StateT.run_map, StateT.run_map] at called
  simp only [wrapperP, StateT.run] at called
  simp only [StateT.run] at opened
  rw [opened] at called
  simp only [map_pure, mem_support_pure_iff] at called
  cases called
  exact ⟨rfl, rfl⟩
end Service
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.tagged_word_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.tagged_word_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.tagged_view_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.tagged_view_roster
