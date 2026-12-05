-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerRootsFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLowFacts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowCounter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientAcceptNone
/-! Actual original client ledger Accept preserves exact public transcript/producer history through every outcome. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerAccept
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
variable {n : Nat} {I KemSK P E R Error World : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
local notation "ambient" => RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
  (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin RegistrationNativePlatformOrdinaryExperiment.canonicalWire


local notation "Receipt" => RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "actualTyped" => (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
  (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query))



local notation "Obs" => RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs
local notation "WordState" => (ModelState × Receipt)



local notation "typedSource" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate exposed


local notation "Indexed" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)



local notation "selectedService" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service configuration created credential selected pairs publicKey challenge candidate


local notation "ClientState" => RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK
local notation "History" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.History

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual Get-derived raw Accept callback preserves public parser-prefix and same-producer receipts when its literal public entry is appended. -/
theorem low_accept_history (selectedAccept : Nat) (raw : Slice U8)
    (clientBefore : ClientState) (before : WordState × List Entry)
    (result : (Option Nat × ClientState) × (WordState × List Entry))
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) before)
    (history : History RegistrationNativeConcreteCodec.wire clientBefore.ledger.ledger.transcript before.2
      before.1.1.1.1.1.parsedAccepts before.1.1.1.1.1.server.sessions.length)
    (sampled : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow none (.inl (.inr (.accept raw)))).run clientBefore)).run before)) :
    History RegistrationNativeConcreteCodec.wire
      (clientBefore.ledger.ledger.transcript ++ [⟨.inl (.inr (.accept (TranscriptAuthParts.absSlice raw))), result.1.1⟩])
      result.2.2 result.2.1.1.1.1.1.parsedAccepts result.2.1.1.1.1.1.server.sessions.length := by
  have facts := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLowFacts.query_facts
    configuration created credential selected pairs publicKey challenge candidate selectedAccept none (.inl (.inr (.accept raw)))
    clientBefore before result prior sampled
  change result.2.1.1.1.1.1.parsedAccepts = before.1.1.1.1.1.parsedAccepts +
      (RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw)).isSome.toNat ∧
    result.2.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.server.sessions.length + result.1.1.isSome.toNat ∧
    (∀ handle, result.1.1 = some handle → handle = before.1.1.1.1.1.server.sessions.length) at facts
  cases replyEq : result.1.1 with
  | none =>
    have unchanged := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientAcceptNone.nohandle_same
      configuration created credential selected pairs publicKey challenge candidate selectedAccept none raw
      clientBefore result.1.2 before result.2 (by simpa only [← replyEq, Prod.mk.eta] using sampled)
    rw [facts.1, facts.2.1, unchanged]
    simpa only [replyEq, Option.isSome_none, Bool.toNat_false, Nat.add_zero] using
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.accept_none
        RegistrationNativeConcreteCodec.wire clientBefore.ledger.ledger.transcript before.2
        before.1.1.1.1.1.parsedAccepts before.1.1.1.1.1.server.sessions.length (TranscriptAuthParts.absSlice raw) history
  | some handle =>
    obtain ⟨packet, binding, decoded, sameHandle, samePacket, appended, fresh⟩ :=
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientAccept.accept_stamp
        configuration created credential selected pairs publicKey challenge candidate selectedAccept none raw handle
        clientBefore result.1.2 before result.2 prior (by simpa only [← replyEq, Prod.mk.eta] using sampled)
    have joined := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.accept_some
      RegistrationNativeConcreteCodec.wire clientBefore.ledger.ledger.transcript before.2
      before.1.1.1.1.1.parsedAccepts before.1.1.1.1.1.server.sessions.length (TranscriptAuthParts.absSlice raw) binding
      (sameHandle.trans fresh) (by simpa only [samePacket] using decoded) history
    rw [facts.1, facts.2.1, appended]
    simpa only [replyEq, fresh, Option.isSome_some, Bool.toNat_true] using joined
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual original public Accept preserves the exact public parser-prefix, fresh-allocation and same-producer receipt invariant. -/
theorem accept_history (selectedAccept : Nat) (crypto : Pqxdh.Crypto)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (raw : Slice U8) (clientBefore : ClientState) (before : WordState × List Entry)
    (result : (Option Nat × ClientState) × (WordState × List Entry))
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) before)
    (history : History RegistrationNativeConcreteCodec.wire clientBefore.ledger.ledger.transcript before.2
      before.1.1.1.1.1.parsedAccepts before.1.1.1.1.1.server.sessions.length)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential policy refused serverKid bounds
        (.inl (.inl (.inr (.accept raw))))).run clientBefore)).run before)) :
    History RegistrationNativeConcreteCodec.wire result.1.2.ledger.ledger.transcript result.2.2
      result.2.1.1.1.1.1.parsedAccepts result.2.1.1.1.1.1.server.sessions.length := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerSource.accept_source,
    simulateQ_map, StateT.run_map] at called
  obtain ⟨actual, sampled, rfl⟩ := mem_support_map_peel _ _ called
  exact low_accept_history configuration created credential selected pairs publicKey challenge candidate
    selectedAccept raw clientBefore before actual prior history sampled

#guard_full_output_values low_accept_history includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLowFacts.query_facts, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientAccept.accept_stamp, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientAcceptNone.nohandle_same, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.accept_some, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.accept_none]
#guard_full_output_values accept_history includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerSource.accept_source, low_accept_history]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerAccept.low_accept_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerAccept.low_accept_history

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerAccept.accept_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerAccept.accept_history
