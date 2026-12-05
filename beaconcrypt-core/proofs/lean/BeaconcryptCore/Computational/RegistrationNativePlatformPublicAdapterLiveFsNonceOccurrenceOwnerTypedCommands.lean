-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceOwnerBuildFrontend

/-! Every actual typed command and adaptive typed program preserves the same reached native owner-handle range through its original callbacks, draws, failures and full state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement

set_option autoImplicit false
set_option warningAsError true

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A E I : Type} {base : OracleSpec I}
variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (exposed : Bool)

/-- Actual typed coins retain owners and the same provider without discarding their original draws. -/
theorem typed_coin_owner_handles (query : unifSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : OwnerHandles before.2.1.1.beacons before.2.1.2.1.1.keys.length)
    (result : unifSpec.Range query × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inl query)).run before)) :
    OwnerHandles result.2.2.1.1.beacons result.2.2.1.2.1.1.keys.length := by
  simp only [Component.Commands.typedQueries, Component.Commands.lift_observed_run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  have owners := world_query_owner_frame (.inl query) before.2 actual actualSupported
  have provider := world_provider_frame (.inl query) before.2 actual actualSupported
  simpa only [owners, provider] using held

/-- Pure public HMAC evaluation retains the actual entering observations and full Word. -/
theorem typed_hmac_owner_handles (key : PqxdhSecretInputKdf.HmacBlock) (message : Pqxdh.Bytes)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : OwnerHandles before.2.1.1.beacons before.2.1.2.1.1.keys.length)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.hmac key message)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.hmac key message))).run before)) :
    OwnerHandles result.2.2.1.1.beacons result.2.2.1.2.1.1.keys.length := by
  simp only [Component.Commands.typedQueries, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact held

/-- Actual typed hashing retains the private owner range on the same reached masked World result. -/
theorem typed_hash_owner_handles (bytes : Pqxdh.Bytes)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : OwnerHandles before.2.1.1.beacons before.2.1.2.1.1.keys.length)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.hash bytes)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.hash bytes))).run before)) :
    OwnerHandles result.2.2.1.1.beacons result.2.2.1.2.1.1.keys.length := by
  simp only [Component.Commands.typedQueries, Component.Commands.lift_observed_run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  have owners := world_query_owner_frame (.inr (.hash bytes)) before.2 actual actualSupported
  have provider := world_provider_frame (.inr (.hash bytes)) before.2 actual actualSupported
  simpa only [owners, provider] using held

section
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept

/-- Every original typed command supplies its own concrete owner-range transport internally. -/
theorem typed_query_owner_handles (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : OwnerHandles before.2.1.1.beacons before.2.1.2.1.1.keys.length)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed query).run before)) :
    OwnerHandles result.2.2.1.1.beacons result.2.2.1.2.1.1.keys.length := by
  cases query with
  | inl coin => exact typed_coin_owner_handles cfg rootIndex exposed coin before held result supported
  | inr command =>
    cases command with
    | create edPin mlPin keyId => exact typed_create_owner_handles cfg rootIndex exposed edPin mlPin keyId before held result supported
    | bundle owner => exact typed_bundle_owner_handles cfg rootIndex exposed owner before held result supported
    | accept packet =>
      exact typed_accept_owner_handles (n := n) (source := source) (P := P) (KemSK := KemSK)
        (E := E) (base := base) cfg rootIndex exposed packet before held result supported
    | build handle application => exact typed_build_owner_handles cfg rootIndex exposed handle application before held result supported
    | finish owner packet => exact typed_finish_owner_handles cfg rootIndex exposed owner packet before held result supported
    | hmac key message => exact typed_hmac_owner_handles cfg rootIndex exposed key message before held result supported
    | hash bytes => exact typed_hash_owner_handles cfg rootIndex exposed bytes before held result supported
    | serverSend key plaintext =>
      have frame := typed_server_send_owner_provider_frame cfg rootIndex exposed key plaintext before result supported
      simpa only [frame.1, frame.2] using held
    | serverRaw raw =>
      have frame := typed_server_raw_owner_provider_frame cfg rootIndex exposed raw before result supported
      simpa only [frame.1, frame.2] using held
    | beaconSend owner plaintext =>
      have frame := typed_beacon_send_owner_provider_frame cfg rootIndex exposed owner plaintext before result supported
      simpa only [frame.1, frame.2] using held
    | beaconRaw owner raw =>
      have frame := typed_beacon_raw_owner_provider_frame cfg rootIndex exposed owner raw before result supported
      simpa only [frame.1, frame.2] using held

/-- Arbitrary adaptive typed work keeps the same-result owner range, including all original failed replies. -/
theorem typed_program_owner_handles (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : OwnerHandles before.2.1.1.beacons before.2.1.2.1.1.keys.length)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ (Component.Commands.typedQueries cfg rootIndex exposed) work).run before)) :
    OwnerHandles result.2.2.1.1.beacons result.2.2.1.2.1.1.keys.length := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    exact ih reply middle (typed_query_owner_handles cfg rootIndex exposed query before held (reply, middle) queried) result continued

end

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_coin_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_coin_owner_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_hmac_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_hmac_owner_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_hash_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_hash_owner_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_owner_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_program_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_program_owner_handles

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_coin_owner_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_owner_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_provider_frame]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_hmac_owner_handles includes [support_pure]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_hash_owner_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_owner_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_provider_frame]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_owner_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_accept_owner_handles,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_owner_handles,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_server_send_owner_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_beacon_raw_owner_provider_frame]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_program_owner_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_owner_handles]
