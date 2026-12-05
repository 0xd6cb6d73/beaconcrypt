-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSnapshotBounded
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSnapshotOccurrence
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSnapshotLive
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerLiveBudget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionRootBound
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelStartupHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedHistory
/-! The literal stopped live template retains exact private reference alignment from actual startup. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerLiveOccurrence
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
/-- The actual stopped live execution retains a same-run client snapshot state whose Server origins all identify exact producer records. -/
theorem live_snapshot (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (packet : Packet) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (candidate : PqxdhKemIndCca.MlKemSharedSecret) (selectedAccept : Nat)
    (qRead : Nat) (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary ready.initial.public))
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
      result.2.1.1.1.2.2.length ≤ budget.accept + budget.finish ∧
      ∀ (snapshot : RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.ClientSnapshot n source), snapshot ∈ client.snapshots →
        ∀ (info : RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.RootInfo), snapshot.origin = some info → info.kind = .server →
        ∃ entry ∈ result.2.2, info.session = some entry.binding.handle ∧ info.root.bytes = result.2.1.1.2.1.roots entry.binding.root.key ∧
          RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.Good (n := n)
            configuration ready.initial.created ready.initial.credential target.1.val pairs publicKey challenge candidate selectedAccept entry ∧
          RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted entry.binding.root.original ∧
          ∃ index, ∃ bound : index < result.2.1.1.1.2.2.length,
            (result.2.1.1.1.2.2[index]).original = entry.binding.root.original ∧
            (result.2.1.1.1.2.2[index]).word = entry.binding.root.word ∧ index < budget.accept + budget.finish ∧
            (entry.binding.root.word = .atom → RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.ordinal
              (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message entry.binding.root.original)
              (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.labels result.2.1.1.1.2.2) < budget.accept + budget.finish) ∧
            ∀ earlier, ∀ earlierBound : earlier < result.2.1.1.1.2.2.length, earlier < index →
              (result.2.1.1.1.2.2[earlier]).original ≠ entry.binding.root.original ∨
              (result.2.1.1.1.2.2[earlier]).word ≠ entry.binding.root.word := by
  obtain ⟨value, client, reached, decision, invariant, good, count⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSnapshotBounded.live_snapshot
      configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous
      target winning packet ready returned pairs publicKey challenge candidate selectedAccept qRead bounded pool cache roots result called
  refine ⟨value, client, reached, decision, invariant, good, count, ?_⟩
  intro snapshot present info origin server
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSnapshotOccurrence.snapshot_occurrence
    configuration ready.initial.created ready.initial.credential target.1.val pairs publicKey challenge candidate selectedAccept
    result.2 client good invariant (budget.accept + budget.finish) count snapshot present info origin server

#guard_full_output_values live_snapshot includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSnapshotBounded.live_snapshot, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSnapshotOccurrence.snapshot_occurrence]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerLiveOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerLiveOccurrence.live_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerLiveOccurrence.live_snapshot
