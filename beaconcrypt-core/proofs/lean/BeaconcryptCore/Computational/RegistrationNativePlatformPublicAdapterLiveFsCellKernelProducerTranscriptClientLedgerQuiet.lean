-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerRootsFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowCounter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientProgramQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerQuiet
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
local notation "ModeSpec" => RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P

omit material platformOps ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto in
private theorem nonaccept_entry (wire : RegistrationNativeWire.Wire) (query : (ModeSpec).Domain)
    (reply : RegistrationNativeInterface.FullSpec.Range (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query))
    (allowed : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.NonAccept query) :
    RegistrationNativePlatformPublicAdapterTargetCoordinates.parses wire
      (RegistrationNativeInterface.Entry.erase ⟨RegistrationNativePlatformPublicAdapterInterface.nativeQuery query, reply⟩) = false ∧
      ∀ handle, RegistrationNativePlatformPublicAdapterTargetCoordinates.returns handle
        (RegistrationNativeInterface.Entry.erase ⟨RegistrationNativePlatformPublicAdapterInterface.nativeQuery query, reply⟩) = false := by
  rcases query with (coin | command) | secrecy
  · exact ⟨rfl, fun _ => rfl⟩
  · cases command <;> first | exact ⟨rfl, fun _ => rfl⟩ | exact False.elim allowed
  · exact ⟨rfl, fun _ => rfl⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The original lowered public non-Accept callback preserves actual producer entries, parser counter and session allocation length through every internal draw and refused send. -/
theorem query_quiet (selectedAccept : Nat) (crypto : Pqxdh.Crypto)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (ModeSpec).Domain) (clientBefore : ClientState) (before : WordState × List Entry)
    (result : ((ModeSpec).Range query × ClientState) × (WordState × List Entry))
    (allowed : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.NonAccept query)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow.Invariant (setup := setup) clientBefore before)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential policy refused serverKid bounds (.inl query)).run clientBefore)).run before)) :
    result.2.2 = before.2 ∧ result.2.1.1.1.1.1.parsedAccepts = before.1.1.1.1.1.parsedAccepts ∧
      result.2.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.server.sessions.length := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger,
    QueryImpl.mapStateTBase, StateT.run, StateT.mk, bind_pure_comp, simulateQ_map] at called
  change result ∈ support (((fun actual :
    ((RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × RegistrationNativeLedger.State) × ClientState =>
    (actual.1.1, { actual.2 with ledger := actual.1.2 })) <$>
    simulateQ (selectedService selectedAccept) ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow
        (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.scope query clientBefore))
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
        (RegistrationNativeWire.ledgerCodec
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        serverKid bounds .P query).run clientBefore.ledger)).run clientBefore)).run before) at called
  rw [StateT.run_map] at called
  obtain ⟨actual, sampled, rfl⟩ := mem_support_map_peel _ _ called
  exact (RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientProgramQuiet.program_quiet
    configuration created credential selected pairs publicKey challenge candidate selectedAccept
    (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.scope query clientBefore)
    _ clientBefore before actual
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.original_noaccept crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      serverKid bounds query clientBefore.ledger allowed) prior sampled).2
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual public non-Accept callbacks preserve the complete same-producer public history and ledger consistency. -/
theorem nonaccept_history (selectedAccept : Nat) (crypto : Pqxdh.Crypto)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (ModeSpec).Domain) (clientBefore : ClientState) (before : WordState × List Entry)
    (result : ((ModeSpec).Range query × ClientState) × (WordState × List Entry))
    (allowed : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.NonAccept query)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow.Invariant (setup := setup) clientBefore before)
    (consistent : RegistrationNativeLedger.Consistent clientBefore.ledger)
    (history : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.History RegistrationNativeConcreteCodec.wire
      clientBefore.ledger.ledger.transcript before.2 before.1.1.1.1.1.parsedAccepts before.1.1.1.1.1.server.sessions.length)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential policy refused serverKid bounds (.inl query)).run clientBefore)).run before)) :
    RegistrationNativeLedger.Consistent result.1.2.ledger ∧
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.History RegistrationNativeConcreteCodec.wire
        result.1.2.ledger.ledger.transcript result.2.2 result.2.1.1.1.1.1.parsedAccepts result.2.1.1.1.1.1.server.sessions.length := by
  obtain ⟨next, reply, _projected, appended⟩ := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerTrace.interpreted_trace
    (selectedService selectedAccept) crypto created credential policy refused serverKid bounds query clientBefore before result consistent called
  have quiet := query_quiet configuration created credential selected pairs publicKey challenge candidate selectedAccept crypto
    policy refused serverKid bounds query clientBefore before result allowed prior called
  refine ⟨next, ?_⟩
  rw [appended, quiet.1, quiet.2.1, quiet.2.2]
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.nonaccept
    RegistrationNativeConcreteCodec.wire _ _ _ _ _
    (nonaccept_entry RegistrationNativeConcreteCodec.wire query reply allowed).1
    (nonaccept_entry RegistrationNativeConcreteCodec.wire query reply allowed).2 history

#guard_full_output_values query_quiet includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.original_noaccept, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientProgramQuiet.program_quiet]
#guard_full_output_values nonaccept_history includes [query_quiet, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerTrace.interpreted_trace, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.nonaccept]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerQuiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerQuiet.query_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerQuiet.query_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerQuiet.nonaccept_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerQuiet.nonaccept_history
