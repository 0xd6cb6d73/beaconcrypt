-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame
import BeaconcryptCore.Computational.PqxdhEnvironmentForward
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerTrace
variable {Reader Response : Type}
private theorem native_trace (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativeInterface.FullSpec.Domain) (before : RegistrationNativeLedger.State)
    (result : RegistrationNativeInterface.FullSpec.Range query × RegistrationNativeLedger.State)
    (supported : result ∈ support ((RegistrationNativeLedger.handler crypto codec serverKid bounds query).run before)) :
    result.2.transcript = before.transcript ++ [⟨query, result.1⟩] := by
  cases query with
  | inl core =>
      rw [RegistrationNativeLedger.query_forward, support_map] at supported
      obtain ⟨reply, _reached, rfl⟩ := supported
      rfl
  | inr secrecy =>
      rw [RegistrationNativeLedger.query_secrecy, support_map] at supported
      obtain ⟨reply, _reached, rfl⟩ := supported
      rfl

/-- The actual original handler preserves ledger consistency and appends exactly its source native query/reply. -/
theorem original_trace (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain) (before : RegistrationNativeLedger.State)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × RegistrationNativeLedger.State)
    (consistent : RegistrationNativeLedger.Consistent before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds .P query).run before)) :
    RegistrationNativeLedger.Consistent result.2 ∧
      ∃ reply : RegistrationNativeInterface.FullSpec.Range (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query),
        result.1 = RegistrationNativeInterface.project .P (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) reply ∧
        result.2.transcript = before.transcript ++ [⟨RegistrationNativePlatformPublicAdapterInterface.nativeQuery query, reply⟩] := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.original_source, support_map] at supported
  obtain ⟨actual, reached, rfl⟩ := supported
  have source := PqxdhDeploymentEnvironment.support_simulateQ_subset RegistrationNativePlatformPublicAdapterLedgerCompile.lower _ reached
  exact ⟨RegistrationNativeLedger.query_consistent crypto codec serverKid bounds _ before consistent actual source, actual.1, rfl, native_trace crypto codec serverKid bounds _ before actual source⟩
/-- The original public transcript appends the erasure of that same actual native query/reply, with no omitted secrecy draws or failure branch. -/
theorem public_trace (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain) (before : RegistrationNativeLedger.State)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × RegistrationNativeLedger.State)
    (consistent : RegistrationNativeLedger.Consistent before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds .P query).run before)) :
    RegistrationNativeLedger.Consistent result.2 ∧
      ∃ reply : RegistrationNativeInterface.FullSpec.Range (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query),
        result.1 = RegistrationNativeInterface.project .P (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) reply ∧
        result.2.ledger.transcript = before.ledger.transcript ++ [RegistrationNativeInterface.Entry.erase ⟨RegistrationNativePlatformPublicAdapterInterface.nativeQuery query, reply⟩] := by
  obtain ⟨next, reply, projected, appended⟩ := original_trace crypto codec serverKid bounds query before result consistent supported
  refine ⟨next, reply, projected, ?_⟩
  unfold RegistrationNativeLedger.Consistent at consistent next
  simpa only [appended, List.map_append, List.map_cons, List.map_nil, ← consistent] using next

#guard_full_output_values original_trace includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.original_source, PqxdhDeploymentEnvironment.support_simulateQ_subset, RegistrationNativeLedger.query_consistent]
#guard_full_output_values public_trace includes [original_trace]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerTrace.original_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerTrace.original_trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerTrace.public_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerTrace.public_trace
