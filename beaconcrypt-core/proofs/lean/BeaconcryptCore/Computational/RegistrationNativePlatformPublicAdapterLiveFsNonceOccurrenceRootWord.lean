-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceRootRecordDispatch

/-! Complete actual typed, raw and four-way Word work preserves the internal root-table and memo invariant on full returned results, with adaptive replies, arbitrary observations/transcripts and original draws intact. -/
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

/-- Actual typed coins retain root state and their original draw. -/
private theorem typed_coin_root_state_invariant (query : unifSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : RootStateInvariant rootIndex before.2)
    (result : unifSpec.Range query × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inl query)).run before)) :
    RootStateInvariant rootIndex result.2.2 := by
  simp only [Component.Commands.typedQueries, Component.Commands.lift_observed_run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact world_query_root_state_invariant rootIndex (.inl query) before.2 held actual actualSupported

/-- Pure public HMAC evaluation retains the actual entering observations and full root state. -/
private theorem typed_hmac_root_state_invariant (key : PqxdhSecretInputKdf.HmacBlock) (message : Pqxdh.Bytes)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : RootStateInvariant rootIndex before.2)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.hmac key message)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.hmac key message))).run before)) :
    RootStateInvariant rootIndex result.2.2 := by
  simp only [Component.Commands.typedQueries, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact held

/-- Actual typed hashing retains the root condition on the same reached masked World result. -/
private theorem typed_hash_root_state_invariant (bytes : Pqxdh.Bytes)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : RootStateInvariant rootIndex before.2)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.hash bytes)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.hash bytes))).run before)) :
    RootStateInvariant rootIndex result.2.2 := by
  simp only [Component.Commands.typedQueries, Component.Commands.lift_observed_run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact world_query_root_state_invariant rootIndex (.inr (.hash bytes)) before.2 held actual actualSupported


section
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept

/-- Every original typed command supplies its own concrete root-state transport internally. -/
theorem typed_query_root_state_invariant (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : RootStateInvariant rootIndex before.2)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed query).run before)) :
    RootStateInvariant rootIndex result.2.2 := by
  cases query with
  | inl coin => exact typed_coin_root_state_invariant cfg rootIndex exposed coin before held result supported
  | inr command =>
    cases command with
    | create edPin mlPin keyId => exact typed_create_root_state_invariant cfg rootIndex exposed rootIndex edPin mlPin keyId before held result supported
    | bundle owner => exact typed_bundle_root_state_invariant cfg rootIndex exposed rootIndex owner before held result supported
    | accept packet =>
      exact typed_accept_root_state_invariant (n := n) (source := source) (P := P) (KemSK := KemSK)
        (E := E) (base := base) cfg rootIndex exposed packet before held result supported
    | build handle application => exact typed_build_root_state_invariant cfg rootIndex exposed handle application before held result supported
    | finish owner packet => exact typed_finish_root_state_invariant cfg rootIndex exposed owner packet before held result supported
    | hmac key message => exact typed_hmac_root_state_invariant cfg rootIndex exposed key message before held result supported
    | hash bytes => exact typed_hash_root_state_invariant cfg rootIndex exposed bytes before held result supported
    | serverSend key plaintext =>
      exact typed_server_send_root_state_invariant cfg rootIndex exposed key plaintext before held result supported
    | serverRaw raw =>
      exact typed_server_raw_root_state_invariant cfg rootIndex exposed raw before held result supported
    | beaconSend owner plaintext =>
      exact typed_beacon_send_root_state_invariant cfg rootIndex exposed owner plaintext before held result supported
    | beaconRaw owner raw =>
      exact typed_beacon_raw_root_state_invariant cfg rootIndex exposed owner raw before held result supported

end

/-- Arbitrary adaptive typed work keeps the same-result root condition, including all original failed replies. -/
theorem typed_program_root_state_invariant (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : RootStateInvariant rootIndex before.2)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ (Component.Commands.typedQueries cfg rootIndex exposed) work).run before)) :
    RootStateInvariant rootIndex result.2.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    exact ih reply middle (typed_query_root_state_invariant cfg rootIndex exposed query before held (reply, middle) queried) result continued

variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

/-- Raw parsing and exact byte-result maps preserve the same reached root condition through all actual typed work. -/
theorem low_root_state_invariant (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n source P KemSK)
    (held : RootStateInvariant rootIndex before)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option CellService.Handle)) × State n source P KemSK)
    (supported : result ∈ support ((Component.Commands.lowQueries cfg rootIndex parsed query).run before)) :
    RootStateInvariant rootIndex result.2 := by
  simp only [Component.Commands.lowQueries, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact typed_program_root_state_invariant cfg rootIndex _ _ ([], before) held actual actualSupported

omit [AdapterSealPrimitive.Operations] in
/-- The actual masked public view retains root state on its full result, with all other real state intact. -/
theorem view_root_state_invariant (before : State n source P KemSK) (held : RootStateInvariant rootIndex before)
    (result : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle × State n source P KemSK)
    (supported : result ∈ support ((Component.viewWord).run before)) :
    RootStateInvariant rootIndex result.2 := by
  simp only [Component.viewWord, Component.cellWork, viewQuery, StateT.run,
    simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact root_state_transport rootIndex before _ held rfl rfl

omit [AdapterSealPrimitive.Operations] in
/-- Every actual transcript/policy disclosure retains root state on the same supported full result. -/
theorem read_root_state_invariant
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : State n source P KemSK) (held : RootStateInvariant rootIndex before)
    (result : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK × State n source P KemSK)
    (supported : result ∈ support ((Component.readWord created credential target transcript request).run before)) :
    RootStateInvariant rootIndex result.2 := by
  simp only [Component.readWord, Component.cellWork, readQuery, StateT.run,
    simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨reply, _, rfl⟩ := supported
  exact root_state_transport rootIndex before _ held rfl rfl

/-- The optional original KEM reveal retains the same root state with the actual provider result. -/
theorem read_kem_root_state_invariant (handle : Nat) (before : State n source P KemSK)
    (held : RootStateInvariant rootIndex before)
    (result : Option KemSK × State n source P KemSK)
    (supported : result ∈ support ((Component.readKem cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle).run before)) :
    RootStateInvariant rootIndex result.2 := by
  change result ∈ support ((Component.routedKem cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge false
    (.inr (.inl (.reveal handle)))).run before) at supported
  exact routed_root_state_invariant cfg.setup rootIndex cfg.selected cfg.pairs cfg.publicKey cfg.challenge false
    (.inr (.inl (.reveal handle))) before held result supported

/-- The complete original four-way Word dispatcher supplies every root-state case internally. -/
theorem word_query_root_state_invariant
    (query : (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK).Domain)
    (before : State n source P KemSK)
    (held : RootStateInvariant rootIndex before)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.wordQueries cfg rootIndex target query).run before)) :
    RootStateInvariant rootIndex result.2 := by
  cases query with
  | view =>
    exact view_root_state_invariant rootIndex before held result supported
  | low parsed query => exact low_root_state_invariant cfg rootIndex parsed query before held result supported
  | read transcript request =>
    exact read_root_state_invariant rootIndex target cfg.created cfg.credential transcript request before held result supported
  | kem handle => exact read_kem_root_state_invariant cfg rootIndex handle before held result supported

/-- Arbitrary adaptive actual Word programs preserve local root state on the SAME full result/state. -/
theorem word_program_root_state_invariant
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK)
    (held : RootStateInvariant rootIndex before)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before)) :
    RootStateInvariant rootIndex result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    exact ih reply middle (word_query_root_state_invariant cfg rootIndex target query before held (reply, middle) queried) result continued

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_program_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_program_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.low_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.low_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.view_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.view_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_kem_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_kem_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_root_state_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_root_state_invariant includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_create_root_state_invariant,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_bundle_root_state_invariant,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_accept_root_state_invariant,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_root_state_invariant,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_finish_root_state_invariant,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_server_send_root_state_invariant,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_beacon_raw_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_program_root_state_invariant includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.low_root_state_invariant includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_program_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.view_root_state_invariant includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_state_transport]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_root_state_invariant includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_state_transport]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_kem_root_state_invariant includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.routed_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_root_state_invariant includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.low_root_state_invariant,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.view_root_state_invariant,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_root_state_invariant,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_kem_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_root_state_invariant includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_root_state_invariant]
