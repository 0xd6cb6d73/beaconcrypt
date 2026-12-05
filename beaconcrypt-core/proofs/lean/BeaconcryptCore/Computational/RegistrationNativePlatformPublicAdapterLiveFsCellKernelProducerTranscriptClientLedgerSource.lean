-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger
/-! The actual public ledger Accept records precisely the reply of its literal Get-derived client Low callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerSource
variable {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source}
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)

/-- Append the literal public Accept bytes and actual reply to the complete native ledger. -/
def recordAccept (raw : Slice U8) (reply : Option Nat) (before : RegistrationNativeLedger.State) : RegistrationNativeLedger.State :=
  RegistrationNativeLedger.record before ⟨.inl (.inr (.accept (TranscriptAuthParts.absSlice raw))), reply⟩

/-- Both native and original public transcripts append the literal Accept bytes and actual reply. -/
theorem record_transcripts (raw : Slice U8) (reply : Option Nat) (before : RegistrationNativeLedger.State) :
    (recordAccept raw reply before).transcript = before.transcript ++ [⟨.inl (.inr (.accept (TranscriptAuthParts.absSlice raw))), reply⟩] ∧
      (recordAccept raw reply before).ledger.transcript = before.ledger.transcript ++ [⟨.inl (.inr (.accept (TranscriptAuthParts.absSlice raw))), reply⟩] :=
  ⟨rfl, rfl⟩

/-- The original lowered ledger runs one actual Accept callback and appends exactly its raw query and reply, retaining the same reached client state. -/
theorem accept_source (crypto : Pqxdh.Crypto)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (policy : Policy n source) (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (raw : Slice U8) (before : ClientState n source KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential policy refused serverKid bounds
      (.inl (.inl (.inr (.accept raw))))).run before =
      (fun actual : Option Nat × ClientState n source KemSK =>
        (actual.1, { actual.2 with ledger := recordAccept raw actual.1 before.ledger })) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow none (.inl (.inr (.accept raw)))).run before := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger,
    QueryImpl.mapStateTBase, StateT.run, StateT.mk, bind_pure_comp]
  have original := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.accept_source crypto
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    serverKid bounds raw before.ledger
  change _ = (fun reply : Option Nat => (reply, recordAccept raw reply before.ledger)) <$>
    RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inr (.accept raw)) at original
  have lifted := congrArg (fun work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec (Option Nat × RegistrationNativeLedger.State) =>
    (fun actual : (Option Nat × RegistrationNativeLedger.State) × ClientState n source KemSK =>
      (actual.1.1, { actual.2 with ledger := actual.1.2 })) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow none) work).run before) original
  simp only [simulateQ_map, StateT.run_map,
    RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query, Functor.map_map] at lifted
  convert lifted using 1 <;> rfl

#guard_full_output_values recordAccept includes [RegistrationNativeLedger.record]
#guard_full_output_values accept_source includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.accept_source]
#guard_full_output_values RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger includes [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.scope]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerSource.recordAccept' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerSource.recordAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerSource.record_transcripts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerSource.record_transcripts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerSource.accept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerSource.accept_source
