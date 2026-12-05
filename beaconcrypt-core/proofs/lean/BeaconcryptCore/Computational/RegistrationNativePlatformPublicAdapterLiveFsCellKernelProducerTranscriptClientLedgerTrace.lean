-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerTrace
variable {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source}
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)

/-- The original client ledger's supported public result retains the same native ledger AST support before its actual Low interpretation. -/
theorem original_support (crypto : Pqxdh.Crypto)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (policy : Policy n source) (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain) (before : ClientState n source KemSK)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × ClientState n source KemSK)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential policy refused serverKid bounds (.inl query)).run before)) :
    (result.1, result.2.ledger) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        serverKid bounds .P query).run before.ledger) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger,
    QueryImpl.mapStateTBase, StateT.run, StateT.mk, bind_pure_comp] at supported
  obtain ⟨actual, reached, rfl⟩ := mem_support_map_peel _ _ supported
  apply OracleComp.support_simulateQ_run'_subset
    (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow
      (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.scope query before)) _ before
  rw [StateT.run'_eq, support_map]
  exact Set.mem_image_of_mem Prod.fst reached
/-- Every supported original client public callback preserves native/original ledger consistency and appends the same native query/reply erasure. -/
theorem public_trace (crypto : Pqxdh.Crypto)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (policy : Policy n source) (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain) (before : ClientState n source KemSK)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × ClientState n source KemSK)
    (consistent : RegistrationNativeLedger.Consistent before.ledger)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential policy refused serverKid bounds (.inl query)).run before)) :
    RegistrationNativeLedger.Consistent result.2.ledger ∧
      ∃ reply : RegistrationNativeInterface.FullSpec.Range (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query),
        result.1 = RegistrationNativeInterface.project .P (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) reply ∧
        result.2.ledger.ledger.transcript = before.ledger.ledger.transcript ++
          [RegistrationNativeInterface.Entry.erase ⟨RegistrationNativePlatformPublicAdapterInterface.nativeQuery query, reply⟩] :=
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerTrace.public_trace crypto
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    serverKid bounds query before.ledger (result.1, result.2.ledger) consistent
    (original_support crypto created credential policy refused serverKid bounds query before result supported)

/-- The same ledger trace holds under its actual indexed stateful interpreter, with the complete reached backend retained. -/
theorem interpreted_trace {S : Type}
    (implementation : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)) (StateT S ProbComp))
    (crypto : Pqxdh.Crypto)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (policy : Policy n source) (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain) (before : ClientState n source KemSK) (backend : S)
    (result : ((RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × ClientState n source KemSK) × S)
    (consistent : RegistrationNativeLedger.Consistent before.ledger)
    (supported : result ∈ support ((simulateQ implementation
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential policy refused serverKid bounds (.inl query)).run before)).run backend)) :
    RegistrationNativeLedger.Consistent result.1.2.ledger ∧
      ∃ reply : RegistrationNativeInterface.FullSpec.Range (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query),
        result.1.1 = RegistrationNativeInterface.project .P (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) reply ∧
        result.1.2.ledger.ledger.transcript = before.ledger.ledger.transcript ++
          [RegistrationNativeInterface.Entry.erase ⟨RegistrationNativePlatformPublicAdapterInterface.nativeQuery query, reply⟩] := by
  apply public_trace crypto created credential policy refused serverKid bounds query before result.1 consistent
  apply OracleComp.support_simulateQ_run'_subset implementation _ backend
  rw [StateT.run'_eq, support_map]
  exact Set.mem_image_of_mem Prod.fst supported

#guard_full_output_values original_support includes [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger, OracleComp.support_simulateQ_run'_subset]
#guard_full_output_values public_trace includes [original_support, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerTrace.public_trace]
#guard_full_output_values interpreted_trace includes [public_trace, OracleComp.support_simulateQ_run'_subset]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerTrace.original_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerTrace.original_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerTrace.public_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerTrace.public_trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerTrace.interpreted_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerTrace.interpreted_trace
