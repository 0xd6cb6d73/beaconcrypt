-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsWordFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsHistoryUpdate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsRawLive
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsHistoryBase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsServiceTerminal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandlesLive
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomGenericCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomRoster
/-! Every actual tagged Low callback retains historical Beacon root and snapshot receipts together with owner/pool alignment and published-Finish terminality. -/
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

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Source-derived receipt invariant for the concrete tagged client and producer backend. -/
def ClientBirths (state : ProductState) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.RootValid pairs state.2.1.1.1 ∧
    RootBirths liveBirth state.2.1.1.1.1.1.1.beacons state.1.ledger.ledger.transcript state.1.roots ∧
    SnapshotBirths liveBirth state.2.1.1.1.1.1.1.beacons state.1.ledger.ledger.transcript state.1.snapshots ∧
    HistoryDone state.2.1.1.1.1.1.1.beacons state.1.ledger.ledger.transcript ∧
    RegistrationNativeLedger.Consistent state.1.ledger

local notation "Inv" => ClientBirths (n := n) configuration created credential selected pairs publicKey challenge candidate

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A Low callback takes its view and native source receipt on the same run and retains the full historical invariant. -/
theorem low_births (scope : Option Scope) (query : (Low).Domain) (before : ProductState)
    (result : (Low).Range query × ProductState) (prior : Inv before)
    (called : result ∈ support ((stack (lowG lastOf scope) taggedWord query).run before)) :
    Inv result.2 ∧ result.2.1.ledger = before.1.ledger := by
  obtain ⟨client, current⟩ := before
  rw [stack_apply, support_map] at called
  obtain ⟨point, reached, rfl⟩ := called
  have unfolded : (lowG (source := source) (KemSK := KemSK) lastOf scope query).run client = (do
      let view ← (VSpec RootT ObsT source KemSK).query .view
      let result ← (VSpec RootT ObsT source KemSK).query (.low view.parsed query)
      pure (result.1, afterLowG lastOf scope query result.1 result.2 view client)) := rfl
  rw [unfolded] at reached
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨opening, viewed, low, invoked, rfl⟩ := reached
  have first := tagged_word_frame configuration created credential selected pairs publicKey challenge candidate
    selectedAccept policy .view current opening prior.1 viewed
  have second := tagged_word_frame configuration created credential selected pairs publicKey challenge candidate
    selectedAccept policy (.low opening.1.parsed query) opening.2 low first.1 invoked
  have openedRoots := root_births_frame liveBirth _ _ _ _ first.2.1 first.2.2 (fun _ => rfl) client.roots prior.2.1
  have openedSnapshots := snapshot_births_frame liveBirth _ _ _ _ first.2.2 (fun _ => rfl) client.snapshots prior.2.2.1
  have openedHistory := history_done_frame _ _ _ _ first.2.2 (fun _ => rfl) prior.2.2.2.1
  have keptRoots := root_births_frame liveBirth _ _ _ _ second.2.1 second.2.2 (fun _ => rfl) client.roots openedRoots
  have captured := capture_births liveBirth _ _ client.roots client.snapshots scope query
    (scope.bind opening.1.depth) openedRoots openedSnapshots
  have view := tagged_view_roster configuration created credential selected pairs publicKey challenge candidate
    selectedAccept policy current opening viewed
  have rosterEq : opening.1.roster = RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster opening.2.1.1.1.1.1.1.beacons := by
    rw [view.2]
    exact view.1
  have capturedView : SnapshotBirths liveBirth opening.2.1.1.1.1.1.1.beacons client.ledger.ledger.transcript
      (note scope query (scope.bind opening.1.depth) opening.1.roster client.roots client.snapshots) := by
    rw [rosterEq]
    exact captured
  have keptSnapshots := snapshot_births_frame liveBirth _ _ _ _ second.2.2 (fun _ => rfl) _ capturedView
  have keptHistory := history_done_frame _ _ _ _ second.2.2 (fun _ => rfl) openedHistory
  have born : FinishMakes liveBirth low.2.1.1.1.1.1.1.beacons client.ledger.ledger.transcript query low.1.1 (lastOf low.1.2) := by
    rcases query with (coin | command) | refused
    · trivial
    · cases command with
      | finish index raw =>
        intro application success root selectedRoot
        obtain ⟨owner, _found, receipt, atHandle, consumed, fresh⟩ := tagged_finish_receipt configuration created credential
          selected pairs publicKey challenge candidate selectedAccept policy opening.1.parsed index raw application
          client.ledger.ledger.transcript opening.2 low first.1 openedHistory invoked success root selectedRoot
        exact ⟨owner.kemHandle, raw, receipt, atHandle, consumed, fun published recorded => by rw [fresh] at recorded; cases recorded⟩
      | _ => trivial
    · trivial
  refine ⟨?_, rfl⟩
  exact ⟨second.1, update_root_births liveBirth _ _ client.roots query low.1.1 (lastOf low.1.2) opening.1.tokens keptRoots born,
    keptSnapshots, keptHistory, prior.2.2.2.2⟩
end Service
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.ClientBirths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.ClientBirths

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.low_births' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.low_births
