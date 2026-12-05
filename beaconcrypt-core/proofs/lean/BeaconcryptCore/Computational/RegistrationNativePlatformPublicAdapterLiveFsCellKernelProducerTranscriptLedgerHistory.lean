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
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptReadFrame
/-! The original adaptive public/read client retains literal transcript chronology and exact producer receipts through every reached native state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory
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
local notation "RecordSpec" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) PqxdhDeploymentInterface.Mode.P
local notation "RootsInvariant" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow.Invariant (setup := setup)

/-- The actual original public ledger is consistent and identifies each exact producer by its fresh handle and parsed prefix. -/
def Invariant (client : ClientState) (before : WordState × List Entry) : Prop :=
  RegistrationNativeLedger.Consistent client.ledger ∧
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.History RegistrationNativeConcreteCodec.wire
      client.ledger.ledger.transcript before.2 before.1.1.1.1.1.parsedAccepts before.1.1.1.1.1.server.sessions.length

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual original public callback preserves exact producer/public history, with its reached source roster invariant supplied by the same execution induction. -/
theorem client_public (selectedAccept : Nat) (crypto : Pqxdh.Crypto)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (ModeSpec).Domain) (clientBefore : ClientState) (before : WordState × List Entry)
    (result : ((ModeSpec).Range query × ClientState) × (WordState × List Entry))
    (roots : RootsInvariant clientBefore before) (prior : Invariant clientBefore before)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential policy refused serverKid bounds (.inl query)).run clientBefore)).run before)) :
    Invariant result.1.2 result.2 := by
  by_cases allowed : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.NonAccept query
  · exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerQuiet.nonaccept_history
      configuration created credential selected pairs publicKey challenge candidate selectedAccept crypto policy refused serverKid bounds
      query clientBefore before result allowed roots prior.1 prior.2 called
  · rcases query with (coin | command) | secrecy
    · exact False.elim (allowed trivial)
    · cases command <;> try exact False.elim (allowed trivial)
      exact ⟨(RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerTrace.interpreted_trace
        (selectedService selectedAccept) crypto created credential policy refused serverKid bounds _ clientBefore before result prior.1 called).1,
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerAccept.accept_history
          configuration created credential selected pairs publicKey challenge candidate selectedAccept crypto policy refused serverKid bounds
          _ clientBefore before result roots.1 prior.2 called⟩
    · exact False.elim (allowed trivial)
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual original public/private-read callback preserves exact same-producer public history. -/
theorem client_ledger (selectedAccept : Nat) (crypto : Pqxdh.Crypto)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RecordSpec).Domain) (clientBefore : ClientState) (before : WordState × List Entry)
    (result : ((RecordSpec).Range query × ClientState) × (WordState × List Entry))
    (roots : RootsInvariant clientBefore before) (prior : Invariant clientBefore before)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential policy refused serverKid bounds query).run clientBefore)).run before)) :
    Invariant result.1.2 result.2 := by
  cases query with
  | inl query =>
    exact client_public configuration created credential selected pairs publicKey challenge candidate
      selectedAccept crypto policy refused serverKid bounds query clientBefore before result roots prior called
  | inr request =>
    have framed := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptReadFrame.client_read_frame
      configuration created credential selected pairs publicKey challenge candidate selectedAccept policy refused request clientBefore before result called
    have ledger := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptReadFrame.client_read_ledger
      configuration created credential selected pairs publicKey challenge candidate selectedAccept policy refused request clientBefore before result called
    simpa only [Invariant, ledger, framed.1, framed.2.1, framed.2.2] using prior

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The full actual adaptive public/read client preserves its source roster and exact producer/public transcript history together. -/
theorem client_program {Value : Type} (selectedAccept : Nat) (crypto : Pqxdh.Crypto)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp RecordSpec Value) (clientBefore : ClientState) (before : WordState × List Entry)
    (result : (Value × ClientState) × (WordState × List Entry))
    (roots : RootsInvariant clientBefore before) (prior : Invariant clientBefore before)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential policy refused serverKid bounds) work).run clientBefore)).run before)) :
    RootsInvariant result.1.2 result.2 ∧ Invariant result.1.2 result.2 := by
  induction work using OracleComp.inductionOn generalizing clientBefore before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    cases called
    exact ⟨roots, prior⟩
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨actual, first, rest⟩ := called
    exact ih actual.1.1 actual.1.2 actual.2 result
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLedger.client_ledger configuration created credential
        selected pairs publicKey challenge candidate selectedAccept crypto policy refused serverKid bounds query clientBefore before actual roots first)
      (client_ledger configuration created credential selected pairs publicKey challenge candidate selectedAccept crypto policy refused serverKid bounds
        query clientBefore before actual roots prior first) rest

#guard_full_output_values client_public includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerQuiet.nonaccept_history, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerAccept.accept_history, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerTrace.interpreted_trace]
#guard_full_output_values client_ledger includes [client_public, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptReadFrame.client_read_frame, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptReadFrame.client_read_ledger]
#guard_full_output_values client_program includes [client_ledger, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLedger.client_ledger]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.Invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.Invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.client_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.client_public

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.client_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.client_ledger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.client_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.client_program
