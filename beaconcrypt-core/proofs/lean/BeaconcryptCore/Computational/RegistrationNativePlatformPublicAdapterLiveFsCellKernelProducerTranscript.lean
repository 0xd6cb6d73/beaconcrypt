-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionRootBound
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelStartupHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptSnapshot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationIndexed
/-! Every exact producer in the same actual stopped live source execution has its literal public Accept bytes, public parser ordinal and complete authenticated public key tuple. Selection uses the fresh private session handle and retained binding roster, never root bytes, key-ID serialization uniqueness or a supplied source chronology law. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscript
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
/-- The same actual stopped live execution identifies each retained producer with its own literal public Accept, parsed ordinal and same-context authenticated key tuple, retaining all operational failure branches and adaptive reads. -/
theorem live_receipts (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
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
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.Invariant client result.2 ∧
      ∀ entry ∈ result.2.2, ∃ raw,
        PqxdhDeploymentTranscript.acceptOf client.ledger.ledger.transcript entry.binding.handle = some raw ∧
        RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some entry.binding.context.packet ∧
        PqxdhDeploymentTranscript.candidateOf
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)) raw =
          some (RegistrationRootInput.candidate entry.binding.context.packet) ∧
        RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal RegistrationNativeConcreteCodec.wire
          client.ledger.ledger.transcript entry.binding.handle = some entry.ordinal ∧
        PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate entry.binding.context.packet) =
          some (RegistrationRootInput.identity entry.binding.context.authenticated.registration,
            RegistrationRootInput.keys entry.binding.context.authenticated.registration) := by
  obtain ⟨value, client, supported, decision, roster, good, history⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptSnapshot.live_history
      configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous
      target winning packet ready returned pairs publicKey challenge candidate selectedAccept pool cache roots result called
  have authenticated := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationIndexed.program_invariant
    configuration ready.initial.created ready.initial.credential target.1.val pairs publicKey challenge candidate selectedAccept
    _ _ result (RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.empty setup.source.crypto) called
  refine ⟨value, client, supported, decision, roster, good, history, ?_⟩
  intro entry present
  obtain ⟨raw, accepted, decoded, ordinal⟩ := history.2.receipts entry present
  have retained : entry.binding ∈ result.2.1.2.retained :=
    Eq.mp (congrArg (fun values => entry.binding ∈ values) roster.1.2.2) (List.mem_map.mpr ⟨entry, present, rfl⟩)
  exact ⟨raw, accepted, decoded,
    RegistrationNativeKemPublicTarget.candidate_read
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) raw entry.binding.context.packet
      (by simpa only [RegistrationNativeWire.readInit, RegistrationNativePlatformOrdinaryExperiment.canonicalWire] using decoded),
    ordinal, authenticated.2 entry.binding retained⟩
#guard_full_output_values live_receipts includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptSnapshot.live_history, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationIndexed.program_invariant, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationSource.authenticated, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerAccept.accept_history, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend.typedAccept_append, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildConsume.model_build_roster_consumed, RegistrationNativeKemPublicTarget.candidate_read]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscript

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscript.live_receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscript.live_receipts
