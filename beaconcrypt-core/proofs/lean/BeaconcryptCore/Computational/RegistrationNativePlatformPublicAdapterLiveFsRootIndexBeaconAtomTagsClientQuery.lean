-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsClientFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsClientRead
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerTrace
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
/-! Every actual adversary query preserves the closed historical Beacon root/snapshot invariant, reconciling the native ledger and all public appends. -/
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

open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (scopeG)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack_run)
local notation "codec" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service
  RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.wordTG

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- All non-Finish public commands retain historical receipts through their actual adaptive Low callbacks and public append. -/
theorem nonfinish_births (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (refused : Option Nat) (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (outside : NonFinish query) (before : ProductState)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × ProductState) (prior : Inv before)
    (called : result ∈ support ((stack (ledgerG lastOf crypto serverKid bounds refused) taggedWord (.inl query)).run before)) : Inv result.2 := by
  obtain ⟨client, current⟩ := before
  rw [stack_apply, support_map] at called
  obtain ⟨point, reached, rfl⟩ := called
  have unfolded : (ledgerG (source := source) (KemSK := KemSK) lastOf crypto serverKid bounds refused (.inl query)).run client =
      (simulateQ (lowG lastOf (scopeG query client))
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds .P) query).run client.ledger)).run client >>=
        fun result => pure (result.1.1, { result.2 with ledger := result.1.2 }) := rfl
  rw [unfolded, simulateQ_bind, StateT.run_bind, stack_run] at reached
  simp only [simulateQ_pure, StateT.run_pure, bind_map_left, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨middle, consumed, rfl⟩ := reached
  have kept := OracleComp.simulateQ_run_preserves_inv_of_query (stack (lowG lastOf (scopeG query client)) taggedWord)
    (fun state : ProductState => Inv state ∧ state.1.ledger = client.ledger)
    (fun low state held next invoked => by
      have step := low_births configuration created credential selected pairs publicKey challenge candidate selectedAccept policy
        (scopeG query client) low state next held.1 invoked
      exact ⟨step.1, step.2.trans held.2⟩)
    _ (client, current) ⟨prior, rfl⟩ middle consumed
  have sourceCall : middle.1 ∈ support
      (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds .P) query).run client.ledger) := by
    apply OracleComp.support_simulateQ_run'_subset (stack (lowG lastOf (scopeG query client)) taggedWord) _ (client, current)
    rw [StateT.run'_eq, support_map]
    exact ⟨middle, consumed, rfl⟩
  obtain ⟨consistent, nativeReply, _projected, appended⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerTrace.public_trace
      crypto codec serverKid bounds query client.ledger middle.1 prior.2.2.2.2 sourceCall
  have same : ∀ index, PqxdhDeploymentTranscript.finishOf middle.1.2.ledger.transcript index =
      PqxdhDeploymentTranscript.finishOf middle.2.1.ledger.ledger.transcript index := by
    intro index
    rw [appended, kept.2]
    exact finish_lookup_nonfinish client.ledger.ledger.transcript query outside nativeReply index
  exact ⟨kept.1.1,
    root_births_frame liveBirth _ _ _ _ (handles_refl _) (fun _ done => done) same middle.2.1.roots kept.1.2.1,
    snapshot_births_frame liveBirth _ _ _ _ (fun _ done => done) same middle.2.1.snapshots kept.1.2.2.1,
    history_done_frame _ _ _ _ (fun _ done => done) same kept.1.2.2.2.1, consistent⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual public command and live read preserves the closed historical source invariant. -/
theorem query_births (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (refused : Option Nat) (query : (RecordSpec).Domain) (before : ProductState)
    (result : (RecordSpec).Range query × ProductState) (prior : Inv before)
    (called : result ∈ support ((stack (ledgerG lastOf crypto serverKid bounds refused) taggedWord query).run before)) : Inv result.2 := by
  cases query with
  | inr request =>
    exact read_births configuration created credential selected pairs publicKey challenge candidate selectedAccept policy
      crypto serverKid bounds refused request before result prior called
  | inl query =>
    by_cases outside : NonFinish query
    · exact nonfinish_births configuration created credential selected pairs publicKey challenge candidate selectedAccept policy
        crypto serverKid bounds refused query outside before result prior called
    · rcases query with (coin | command) | secrecy
      · exact False.elim (outside trivial)
      · cases command with
        | finish index raw =>
          exact finish_births configuration created credential selected pairs publicKey challenge candidate selectedAccept policy
            crypto serverKid bounds refused index raw before result prior called
        | _ => exact False.elim (outside (by trivial))
      · cases secrecy <;> exact False.elim (outside trivial)
end Service
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.nonfinish_births' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.nonfinish_births

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.query_births' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.query_births
