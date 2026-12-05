-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsWordSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsRawLive
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsHistoryBase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsServiceTerminal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandlesLive
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomGenericCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomRoster
/-! A successful tagged Finish names the exact native callback, historical pool row, root tag, consumed owner and previously absent public Finish input. -/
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

open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (lastOf lastTag)
local notation "liveBirth" => LiveBirth (n := n) configuration created credential selected pairs publicKey challenge candidate

attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The tagged callback retains its actual raw response and exact newly appended report. -/
theorem tagged_finish_source (ordinal index : Nat) (raw : Slice U8) (before : Tagged)
    (result : (Option Pqxdh.Bytes × ObsT) × Tagged)
    (called : result ∈ support ((taggedWord (.low ordinal (.inl (.inr (.finish index raw))))).run before)) :
    ((result.1.1, result.1.2.1), result.2.1) ∈ support ((selectedService selectedAccept
      (.inl (.inl (ordinal, .inl (.inr (.finish index raw)))))).run before.1) ∧
    result.1.2.2 = report (Trace before.1) (Trace result.2.1) := by
  simp only [wordTG, wrapperP, StateT.run, Functor.map_map] at called
  obtain ⟨plain, reached, rfl⟩ := mem_support_map_peel _ _ called
  exact ⟨reached, rfl⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every successful tagged Finish supplies a source receipt for its chosen root and consumes a previously unpublished owner. -/
theorem tagged_finish_receipt (ordinal index : Nat) (raw : Slice U8) (application : Pqxdh.Bytes)
    (transcript : List PqxdhDeploymentInterface.Entry) (before : Tagged) (result : (Option Pqxdh.Bytes × ObsT) × Tagged)
    (valid : RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.RootValid pairs before.1.1.1)
    (history : HistoryDone before.1.1.1.1.1.1.beacons transcript)
    (called : result ∈ support ((taggedWord (.low ordinal (.inl (.inr (.finish index raw))))).run before))
    (success : result.1.1 = some application) (rootValue : RootT) (selectedRoot : lastOf result.1.2 = some rootValue) :
    ∃ owner : RegistrationNativeBeaconFrontend.Owner source,
      before.1.1.1.1.1.1.beacons[index]? = some owner ∧ liveBirth index owner.kemHandle raw rootValue.2 ∧
      HandleAt result.2.1.1.1.1.1.1.beacons index owner.kemHandle ∧ NativeDone index result.2.1.1.1.1.1.1.beacons ∧
      PqxdhDeploymentTranscript.finishOf transcript index = none := by
  obtain ⟨native, reported⟩ := tagged_finish_source configuration created credential selected pairs publicKey challenge candidate
    selectedAccept policy ordinal index raw before result called
  rw [success] at native
  obtain ⟨owner, found, born⟩ := service_finish_birth configuration created credential selected pairs publicKey challenge candidate
    selectedAccept ordinal index raw application result.1.2.1 before.1 result.2.1 valid native
  have tagged : rootValue.2 = lastTag (report (Trace before.1) (Trace result.2.1)) := by
    unfold lastOf at selectedRoot
    obtain ⟨value, _present, same⟩ := Option.map_eq_some_iff.mp selectedRoot
    cases same
    exact congrArg lastTag reported
  have kept := tagged_word_frame configuration created credential selected pairs publicKey challenge candidate selectedAccept policy
    (.low ordinal (.inl (.inr (.finish index raw)))) before result valid called
  have atHandle : HandleAt before.1.1.1.1.1.1.beacons index owner.kemHandle := by
    simp only [HandleAt, List.getElem?_map, found, Option.map_some]
  have consumed := service_finish_consumes configuration created credential selected pairs publicKey challenge candidate
    selectedAccept ordinal index raw application result.1.2.1 before.1 result.2.1 native
  have fresh : PqxdhDeploymentTranscript.finishOf transcript index = none := by
    cases recorded : PqxdhDeploymentTranscript.finishOf transcript index with
    | none => rfl
    | some earlier =>
      exact False.elim (service_finish_no_repeat configuration created credential selected pairs publicKey challenge candidate
        selectedAccept ordinal index raw application result.1.2.1 before.1 result.2.1 (history index earlier recorded) native)
  refine ⟨owner, found, ?_, handle_at_frame _ _ kept.2.1 index owner.kemHandle atHandle, consumed, fresh⟩
  rw [tagged]
  exact born
end Service
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.tagged_finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.tagged_finish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.tagged_finish_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.tagged_finish_receipt
