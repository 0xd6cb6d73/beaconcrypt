-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionRootBound
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelStartupHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptStartup
/-! The same actual stopped live execution carries literal public parser chronology for every exact private producer receipt, derived from its real cold constructor and adaptive original public/read client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptSnapshot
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
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)

open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan empty Origin)
local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential

open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Snapshot)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget (recordOwner)

open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessView (viewSnapshot)

open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)
local notation "Record" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) configuration created credential

open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (afterLow)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide (newObs)
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Trace (n := n) configuration created credential


open RegistrationNativePlatformPublicAdapterLiveFsClientLowering (view)
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)



variable {Value : Type}
variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget)
variable (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (previous : P)


local notation "startup" => RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng
local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}



include objects serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual stopped live execution retains the same final client, source roster/window and exact public raw-packet/parsed-ordinal receipt for every private producer. -/
theorem live_history (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (packet : Packet) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (candidate : PqxdhKemIndCca.MlKemSharedSecret) (selectedAccept : Nat)
    (pool : RegistrationNativeSecretWordKemPool.Pool KemSK) (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (result : Bool × ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
      (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace) ×
      RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) × List RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry))
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service
      configuration ready.initial.created ready.initial.credential target.1.val pairs publicKey challenge candidate selectedAccept)
      (RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate setup.source budget filter guess target winning
        ready.initial.created ready.initial.credential ready.initial.public bounds adversary)).run
      (((((RegistrationNativeKemServerState.project ready.initial.state, previous), ((pool, none), [])),
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold cache roots, [])), ⟨none, none, []⟩), []))) :
    ∃ (value : Value) (client : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK),
      ((value, client), result.2) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service
        configuration ready.initial.created ready.initial.credential target.1.val pairs publicKey challenge candidate selectedAccept)
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger setup.source.crypto
          ready.initial.created ready.initial.credential (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential target)
          (some target.2.val) ready.initial.public.serverKeyId bounds) (adversary ready.initial.public)).run
          RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState.initial)).run
        (((((RegistrationNativeKemServerState.project ready.initial.state, previous), ((pool, none), [])),
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold cache roots, [])), ⟨none, none, []⟩), [])) ∧
      result.1 = RegistrationNativePlatformPublicAdapterLiveFsKemExecution.clientDecision setup.source budget filter guess target winning (value, client.ledger) client ∧
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow.Invariant (setup := setup) client result.2 ∧
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.GoodHistory (n := n) configuration ready.initial.created ready.initial.credential
        target.1.val pairs publicKey challenge candidate selectedAccept result.2.2 ∧
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.Invariant client result.2 := by
  have good := RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLedger.live_good configuration ready.initial.created ready.initial.credential
    target.1.val pairs publicKey challenge candidate selectedAccept budget filter guess target winning ready.initial.public bounds adversary
    (RegistrationNativeKemServerState.project ready.initial.state, previous) pool
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold cache roots, []) result called
  simp only [RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate,
    bind_pure_comp, simulateQ_map, StateT.run_map] at called
  obtain ⟨actual, sampled, same⟩ := mem_support_map_peel _ _ called
  have cold := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelStartupHistory.startup_aligned
    setup configuration.generator configuration.view configuration.views objects ensureInit serverEd configuration.mlGeneration
    previous identityIndex identifier rng packet ready returned (pool, none) cache roots
  have initial : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow.Invariant (setup := setup)
      RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState.initial
      (((((RegistrationNativeKemServerState.project ready.initial.state, previous), ((pool, none), [])),
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold cache roots, [])), ⟨none, none, []⟩), []) := by
    refine ⟨⟨cold, ?_, rfl⟩, ?_, ?_⟩
    · simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Covered]
    · intro owner info found
      simp [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState.initial] at found
    · intro snapshot present
      simp [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState.initial] at present
  have counters := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptStartup.cold
    setup configuration.generator configuration.view configuration.views objects ensureInit serverEd configuration.mlGeneration
    previous identityIndex identifier rng packet ready returned
  have history : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.Invariant
      RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState.initial
      (((((RegistrationNativeKemServerState.project ready.initial.state, previous), ((pool, none), [])),
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold cache roots, [])), ⟨none, none, []⟩), []) := by
    refine ⟨rfl, ?_⟩
    change RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.History RegistrationNativeConcreteCodec.wire
      [] [] ready.initial.state.parsedAccepts ready.initial.state.server.sessions.length
    simpa only [counters.1, counters.2, List.length_nil] using
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.empty RegistrationNativeConcreteCodec.wire
  have maintained := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.client_program configuration ready.initial.created ready.initial.credential
    target.1.val pairs publicKey challenge candidate selectedAccept setup.source.crypto
    (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential target)
    (some target.2.val) ready.initial.public.serverKeyId bounds (adversary ready.initial.public)
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState.initial _ actual initial history sampled
  have finalState : result.2 = actual.2 := congrArg Prod.snd same
  refine ⟨actual.1.1, actual.1.2, ?_, ?_, ?_, good, ?_⟩
  · simpa only [finalState, Prod.mk.eta] using sampled
  · exact congrArg Prod.fst same
  · simpa only [finalState] using maintained.1
  · simpa only [finalState] using maintained.2


#guard_full_output_values live_history includes [RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate, RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLedger.live_good, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelStartupHistory.startup_aligned, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptStartup.cold, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.client_program]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptSnapshot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptSnapshot.live_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptSnapshot.live_history
