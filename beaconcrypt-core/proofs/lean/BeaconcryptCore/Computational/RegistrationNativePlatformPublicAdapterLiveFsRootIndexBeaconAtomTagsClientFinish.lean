-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsClientLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsLedgerAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsClientFinishSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsHistoryUpdate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsRawLive
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsHistoryBase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsServiceTerminal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandlesLive
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomGenericCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomRoster
/-! The actual public Finish publishes its own historical callback receipt after the native callback and root update. Earlier receipts cannot be overwritten because their owners are terminal. -/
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

open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG lowG afterLowG)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot (note)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
local notation "ProductState" => StateG RootT source KemSK × Tagged
local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec

open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (ledgerG)
local notation "Inv" => ClientBirths (n := n) configuration created credential selected pairs publicKey challenge candidate

attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service
  RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.wordTG
  RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The public Finish branch reconciles its native root receipt with the exact outer ledger append. -/
theorem finish_births (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (refused : Option Nat) (index : Nat) (raw : Slice U8) (before : ProductState)
    (result : Option Pqxdh.Bytes × ProductState) (prior : Inv before)
    (called : result ∈ support ((stack (ledgerG lastOf crypto serverKid bounds refused) taggedWord
      (.inl (.inl (.inr (.finish index raw))))).run before)) : Inv result.2 := by
  obtain ⟨client, current⟩ := before
  rw [stack_finish_source taggedWord lastOf crypto serverKid bounds refused index raw] at called
  obtain ⟨⟨reply, after⟩, reached, rfl⟩ := mem_support_map_peel _ _ called
  have kept := low_births configuration created credential selected pairs publicKey challenge candidate selectedAccept policy
    none (.inl (.inr (.finish index raw))) (client, current) (reply, after) prior reached
  cases reply with
  | none =>
    have same : ∀ target, PqxdhDeploymentTranscript.finishOf
        (RegistrationNativeLedger.record client.ledger ⟨.inl (.inr (.finish index (TranscriptAuthParts.absSlice raw))), none⟩).ledger.transcript target =
        PqxdhDeploymentTranscript.finishOf after.1.ledger.ledger.transcript target := by
      intro target
      rw [kept.2]
      exact finish_lookup_refused client.ledger.ledger.transcript target index (TranscriptAuthParts.absSlice raw)
    exact ⟨kept.1.1,
      root_births_frame liveBirth _ _ _ _ (handles_refl _) (fun _ done => done) same after.1.roots kept.1.2.1,
      snapshot_births_frame liveBirth _ _ _ _ (fun _ done => done) same after.1.snapshots kept.1.2.2.1,
      history_done_frame _ _ _ _ (fun _ done => done) same kept.1.2.2.2.1,
      record_consistent client.ledger _ prior.2.2.2.2⟩
  | some application =>
    rw [stack_apply, support_map] at reached
    obtain ⟨point, reached, same⟩ := reached
    have success : point.1.1 = some application := congrArg Prod.fst same
    have state : after = (point.1.2, point.2) := (congrArg Prod.snd same).symm
    subst after
    have unfolded : (lowG (source := source) (KemSK := KemSK) lastOf none (.inl (.inr (.finish index raw)))).run client = (do
        let view ← (VSpec RootT ObsT source KemSK).query .view
        let result ← (VSpec RootT ObsT source KemSK).query (.low view.parsed (.inl (.inr (.finish index raw))))
        pure (result.1, afterLowG lastOf none (.inl (.inr (.finish index raw))) result.1 result.2 view client)) := rfl
    rw [unfolded] at reached
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
    obtain ⟨opening, viewed, low, invoked, rfl⟩ := reached
    have first := tagged_word_frame configuration created credential selected pairs publicKey challenge candidate
      selectedAccept policy .view current opening prior.1 viewed
    have second := tagged_word_frame configuration created credential selected pairs publicKey challenge candidate
      selectedAccept policy (.low opening.1.parsed (.inl (.inr (.finish index raw)))) opening.2 low first.1 invoked
    have openedRoots := root_births_frame liveBirth _ _ _ _ first.2.1 first.2.2 (fun _ => rfl) client.roots prior.2.1
    have openedSnapshots := snapshot_births_frame liveBirth _ _ _ _ first.2.2 (fun _ => rfl) client.snapshots prior.2.2.1
    have openedHistory := history_done_frame _ _ _ _ first.2.2 (fun _ => rfl) prior.2.2.2.1
    obtain ⟨native, _report⟩ := tagged_finish_source configuration created credential selected pairs publicKey challenge candidate
      selectedAccept policy opening.1.parsed index raw opening.2 low invoked
    rw [success] at native
    have consumed := service_finish_consumes configuration created credential selected pairs publicKey challenge candidate
      selectedAccept opening.1.parsed index raw application low.1.2.1 opening.2.1 low.2.1 native
    have unavailable : NativeDone index opening.2.1.1.1.1.1.1.beacons → False := fun done =>
      service_finish_no_repeat configuration created credential selected pairs publicKey challenge candidate
        selectedAccept opening.1.parsed index raw application low.1.2.1 opening.2.1 low.2.1 done native
    have oldRoots := roots_append_finish liveBirth _ _ client.ledger.ledger.transcript index
      (TranscriptAuthParts.absSlice raw) application second.2.1 second.2.2 unavailable client.roots openedRoots
    have oldSnapshots := snapshots_append_finish liveBirth _ _ client.ledger.ledger.transcript index
      (TranscriptAuthParts.absSlice raw) application second.2.2 unavailable client.snapshots openedSnapshots
    have nextHistory := history_append_finish _ _ client.ledger.ledger.transcript index
      (TranscriptAuthParts.absSlice raw) application second.2.2 consumed openedHistory
    have born : FinishMakes liveBirth low.2.1.1.1.1.1.1.beacons
        (client.ledger.ledger.transcript ++ [⟨.inl (.inr (.finish index (TranscriptAuthParts.absSlice raw))), some application⟩])
        (.inl (.inr (.finish index raw))) low.1.1 (lastOf low.1.2) := by
      intro _actual _returned root selectedRoot
      obtain ⟨owner, _found, receipt, atHandle, done, fresh⟩ := tagged_finish_receipt configuration created credential
        selected pairs publicKey challenge candidate selectedAccept policy opening.1.parsed index raw application
        client.ledger.ledger.transcript opening.2 low first.1 openedHistory invoked success root selectedRoot
      refine ⟨owner.kemHandle, raw, receipt, atHandle, done, ?_⟩
      intro published recorded
      rw [finish_lookup_fresh client.ledger.ledger.transcript index (TranscriptAuthParts.absSlice raw) application fresh] at recorded
      exact (Option.some.inj recorded).symm
    exact ⟨second.1,
      update_root_births liveBirth _ _ client.roots (.inl (.inr (.finish index raw))) low.1.1 (lastOf low.1.2) opening.1.tokens oldRoots born,
      oldSnapshots, nextHistory, record_consistent client.ledger _ prior.2.2.2.2⟩
end Service
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_births' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_births
