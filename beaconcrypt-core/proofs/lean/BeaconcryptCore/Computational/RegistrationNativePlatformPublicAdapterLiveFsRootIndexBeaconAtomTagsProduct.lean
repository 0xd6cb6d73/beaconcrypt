-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsClientQuery
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomProductLib
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomLink
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuildSelected

/-! The actual initialized product execution derives the complete historical Beacon root and snapshot invariant from its physical constructor and exact source callbacks. -/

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
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState)
local notation "Prepared" => RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom (ciphertextOf)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom (libClient productRun)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (decisionG projC)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (headKind headTag taggedKind)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (logged uniformRun)
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

section Source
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
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)
variable {Value : Type}
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget)
variable (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (previous : P)

local notation "startup" => RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng
local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}
local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source


local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "LibState" => (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace) ×
  RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) × List Entry
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (ledgerG)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (initialT lastOf)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom (wordTG)

include objects ensureInit serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every supported actual product run retains its own historical raw Finish receipts. -/
theorem product_births :
    ∀ packet : Packet, ∀ ready, packet.val.1.ready = some ready → ∀ σ : Session, ∀ prepared : Prepared KemSK,
    ∀ candidate roots, ∀ point ∈ support (productRun configuration bounds adversary budget previous ready σ prepared candidate roots),
      ClientBirths (n := n) configuration ready.initial.created ready.initial.credential σ.2.val prepared.pairs
        prepared.publicKey prepared.challenge candidate point.2 := by
  intro packet ready returned σ prepared candidate roots point supported
  let cold : LibState :=
    (((((RegistrationNativeKemServerState.project ready.initial.state, previous), ((RegistrationNativeSecretWordKemPool.empty, none), [])),
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots, [])), ⟨none, none, []⟩), [])
  have noop : (((), ClientState.initial), cold) ∈ support
      (libClient configuration bounds (fun _ => (pure () : OracleComp
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) Unit))
        budget previous ready σ prepared candidate roots) := by
    simp only [libClient, simulateQ_pure, StateT.run_pure, mem_support_pure_iff]
    rfl
  have valid := RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.live_handles
    configuration objects ensureInit serverEd identityIndex identifier rng bounds
    (fun _ => (pure () : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) Unit))
    budget previous packet ready returned σ prepared candidate roots (((), ClientState.initial), cold) noop
  have initial : ClientBirths (n := n) configuration ready.initial.created ready.initial.credential σ.2.val prepared.pairs
      prepared.publicKey prepared.challenge candidate (initialT, cold, fun _ => none) := by
    refine ⟨valid, ?_, ?_, ?_, rfl⟩
    · intro owner info found
      simp [initialT] at found
    · intro snapshot member
      simp [initialT] at member
    · intro index raw found
      change (none : Option Pqxdh.Bytes) = some raw at found
      cases found
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (stack (ledgerG lastOf setup.source.crypto ready.initial.public.serverKeyId bounds (some σ.2.val))
      (wordTG (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service
        configuration ready.initial.created ready.initial.credential σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate σ.1.val)
        (fun state : LibState => state.1.1.1.2.2) ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential σ)))
    (ClientBirths (n := n) configuration ready.initial.created ready.initial.credential σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate)
    (fun query state held next invoked => query_births configuration ready.initial.created ready.initial.credential σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate
      σ.1.val (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential σ)
      setup.source.crypto ready.initial.public.serverKeyId bounds (some σ.2.val) query state next held invoked)
    (adversary ready.initial.public) (initialT, cold, fun _ => none) initial point supported
end Source
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.product_births' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.product_births
