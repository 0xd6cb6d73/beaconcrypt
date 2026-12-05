-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsClientLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsRead
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsHistoryUpdate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsRawLive
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsHistoryBase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsServiceTerminal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandlesLive
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomGenericCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomRoster
/-! Actual live reads preserve the historical Beacon receipts through native getters, stop decisions and private pool reveals. -/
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

open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (ledgerG readG)
local notation "Inv" => ClientBirths (n := n) configuration created credential selected pairs publicKey challenge candidate

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A source live read retains every historical root and snapshot receipt. -/
theorem read_births (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : ProductState)
    (result : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × ProductState)
    (prior : Inv before)
    (called : result ∈ support ((stack (ledgerG lastOf crypto serverKid bounds refused) taggedWord (.inr request)).run before)) : Inv result.2 := by
  obtain ⟨client, current⟩ := before
  rw [stack_apply, support_map] at called
  obtain ⟨point, reached, rfl⟩ := called
  change point ∈ support ((simulateQ taggedWord ((readG (ObsT := ObsT) refused request).run client)).run current) at reached
  have sourceCall : point.1 ∈ support ((readG (ObsT := ObsT) refused request).run client) := by
    apply OracleComp.support_simulateQ_run'_subset taggedWord _ current
    rw [StateT.run'_eq, support_map]
    exact ⟨point, reached, rfl⟩
  obtain ⟨ledger, roots, snapshots⟩ := read_fields refused request client point.1 sourceCall
  have nativeFrame := OracleComp.simulateQ_run_preserves_inv_of_query taggedWord
    (fun state : Tagged => RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.RootValid pairs state.1.1.1 ∧
      HandlePrefix current.1.1.1.1.1.1.beacons state.1.1.1.1.1.1.beacons ∧
      ∀ index, NativeDone index current.1.1.1.1.1.1.beacons → NativeDone index state.1.1.1.1.1.1.beacons)
    (fun query state held next supported => by
      have step := tagged_word_frame configuration created credential selected pairs publicKey challenge candidate
        selectedAccept policy query state next held.1 supported
      exact ⟨step.1, handles_trans _ _ _ held.2.1 step.2.1, fun index done => step.2.2 index (held.2.2 index done)⟩)
    _ current ⟨prior.1, handles_refl _, fun _ held => held⟩ point reached
  refine ⟨nativeFrame.1, ?_, ?_, ?_, ?_⟩
  · change RootBirths liveBirth point.2.1.1.1.1.1.1.beacons point.1.2.ledger.ledger.transcript point.1.2.roots
    rw [ledger, roots]
    exact root_births_frame liveBirth _ _ _ _ nativeFrame.2.1 nativeFrame.2.2 (fun _ => rfl) client.roots prior.2.1
  · change SnapshotBirths liveBirth point.2.1.1.1.1.1.1.beacons point.1.2.ledger.ledger.transcript point.1.2.snapshots
    rw [ledger, snapshots]
    exact snapshot_births_frame liveBirth _ _ _ _ nativeFrame.2.2 (fun _ => rfl) client.snapshots prior.2.2.1
  · change HistoryDone point.2.1.1.1.1.1.1.beacons point.1.2.ledger.ledger.transcript
    rw [ledger]
    exact history_done_frame _ _ _ _ nativeFrame.2.2 (fun _ => rfl) prior.2.2.2.1
  · change RegistrationNativeLedger.Consistent point.1.2.ledger
    rw [ledger]
    exact prior.2.2.2.2
end Service
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.read_births' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.read_births
