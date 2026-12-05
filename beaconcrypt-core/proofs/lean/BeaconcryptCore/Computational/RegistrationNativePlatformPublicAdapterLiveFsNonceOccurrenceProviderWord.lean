-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceProviderCommands

/-! The full actual Word dispatcher retains provider lifetime through raw commands, arbitrary transcript disclosures, views and optional KEM reads. Adaptive execution composes the same reached states; later source interpretation keeps the entire original Word result by forward support inclusion. No read policy, source inverse or caller lifetime premise is required. -/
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
variable {budget : PqxdhDeploymentInterface.Budget}
variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

/-- Actual raw parsing and result maps retain the internally proved typed-provider lifetime. -/
theorem low_provider_lifetime (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option CellService.Handle)) × State n source P KemSK)
    (supported : result ∈ support ((Component.Commands.lowQueries cfg rootIndex parsed query).run before)) :
    ProviderExtends before.1.2.1 result.2.1.2.1 := by
  simp only [Component.Commands.lowQueries, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact typed_program_provider_lifetime cfg rootIndex _ _ ([], before) actual actualSupported

/-- Every branch of the actual four-way Word dispatcher preserves provider lifetime, for ANY transcript. -/
theorem word_query_provider_lifetime
    (query : (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK).Domain)
    (before : State n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.wordQueries cfg rootIndex target query).run before)) :
    ProviderExtends before.1.2.1 result.2.1.2.1 := by
  cases query with
  | view =>
    have frame := view_owner_provider_frame before result supported
    rw [frame.2]
    exact provider_extends_refl _
  | low parsed query => exact low_provider_lifetime cfg rootIndex parsed query before result supported
  | read transcript request =>
    have frame := read_owner_provider_frame target cfg.created cfg.credential transcript request before result supported
    rw [frame.2]
    exact provider_extends_refl _
  | kem handle =>
    exact component_provider_extends cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge false
      (.inr (.inl (.reveal handle))) before result supported

/-- Arbitrary adaptive actual Word programs retain the provider prefix and persistent phase on the SAME full result. -/
theorem word_program_provider_lifetime
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before)) :
    ProviderExtends before.1.2.1 result.2.1.2.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact provider_extends_refl _
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    exact provider_extends_trans _ _ _
      (word_query_provider_lifetime cfg rootIndex target query before (reply, middle) queried)
      (ih reply middle result continued)

/-- A source interpretation preserves the ENTIRE original supported Word result before erasing its separate side state. -/
theorem interpreted_word_provider_lifetime {S J : Type} {targetSpec : OracleSpec J}
    (interpretation : QueryImpl ServiceSpec (StateT S (OracleComp targetSpec)))
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK) (sideBefore : S)
    (result : (A × State n source P KemSK) × S)
    (supported : result ∈ support ((simulateQ interpretation
      ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before)).run sideBefore)) :
    ProviderExtends before.1.2.1 result.1.2.1.2.1 := by
  have original := interpreted_full_result_support interpretation
    ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before) sideBefore result supported
  exact word_program_provider_lifetime cfg rootIndex target work before result.1 original

/-- Every actual adaptive Word continuation retains an already present challenge, including all optional read outcomes. -/
theorem word_program_provider_phase
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK) (marker : PqxdhKemIndCca.MlKem768Ciphertext)
    (present : before.1.2.1.2 = some marker) (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before)) :
    result.2.1.2.1.2 = some marker :=
  (word_program_provider_lifetime cfg rootIndex target work before result supported).2 marker present

/-- The same full-result interpretation retains that phase without conditioning or resampling the source. -/
theorem interpreted_word_provider_phase {S J : Type} {targetSpec : OracleSpec J}
    (interpretation : QueryImpl ServiceSpec (StateT S (OracleComp targetSpec)))
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK) (sideBefore : S) (marker : PqxdhKemIndCca.MlKem768Ciphertext)
    (present : before.1.2.1.2 = some marker) (result : (A × State n source P KemSK) × S)
    (supported : result ∈ support ((simulateQ interpretation
      ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before)).run sideBefore)) :
    result.1.2.1.2.1.2 = some marker :=
  (interpreted_word_provider_lifetime cfg rootIndex target interpretation work before sideBefore result supported).2 marker present

/-- After an atom-bearing actual server entry, arbitrary actual Word work still prevents a later atom-bearing server entry. -/
theorem server_entry_after_word_no_atom (firstIndex secondIndex : Nat) (firstExposed secondExposed : Bool)
    (firstControl secondControl : pqxdh.ServerState) (firstStatus secondStatus : pqxdh.RegistrationStatus)
    (firstAuthenticated secondAuthenticated : registration.AuthenticatedInit)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (firstResult secondResult : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (firstOutcome secondOutcome : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (firstSupported : firstResult ∈ support ((simulateQ
      (Component.ServerAccept.driver cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge firstExposed firstIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server
        firstControl firstStatus firstAuthenticated)).run before))
    (firstSuccessful : firstResult.1 = .ok firstOutcome)
    (firstAtom : rootOutcomeWord firstOutcome = RegistrationNativeSecretWord.Word.atom)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK) A)
    (middle : A × State n source P KemSK)
    (middleSupported : middle ∈ support
      ((simulateQ (Component.wordQueries cfg rootIndex target) work).run firstResult.2.2))
    (observations : List (Option CellService.Handle))
    (secondSupported : secondResult ∈ support ((simulateQ
      (Component.ServerAccept.driver cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge secondExposed secondIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server
        secondControl secondStatus secondAuthenticated)).run (observations, middle.2)))
    (secondSuccessful : secondResult.1 = .ok secondOutcome) :
    rootOutcomeWord secondOutcome ≠ RegistrationNativeSecretWord.Word.atom := by
  have firstPhase := observed_server_entry_atom_phase cfg.setup cfg.checks cfg.representation cfg.created.seed
    cfg.selected cfg.pairs cfg.publicKey cfg.challenge firstExposed firstIndex
    firstControl firstStatus firstAuthenticated before firstResult firstOutcome firstSupported firstSuccessful firstAtom
  have middlePhase := word_program_provider_phase cfg rootIndex target work firstResult.2.2 cfg.challenge firstPhase
    middle middleSupported
  exact observed_server_entry_no_atom cfg.setup cfg.checks cfg.representation cfg.created.seed
    cfg.selected cfg.pairs cfg.publicKey cfg.challenge secondExposed secondIndex cfg.challenge
    secondControl secondStatus secondAuthenticated (observations, middle.2) middlePhase
    secondResult secondOutcome secondSupported secondSuccessful
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence



/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.low_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.low_provider_lifetime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_provider_lifetime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_provider_lifetime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_provider_lifetime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_provider_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_provider_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_provider_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_provider_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_after_word_no_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_after_word_no_atom

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.low_provider_lifetime includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_program_provider_lifetime]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_provider_lifetime includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.low_provider_lifetime, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_owner_provider_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_extends]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_provider_lifetime includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_provider_lifetime, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_extends_trans]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_provider_lifetime includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_full_result_support, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_provider_lifetime]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_provider_phase includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_provider_lifetime]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_provider_phase includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_provider_lifetime]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_after_word_no_atom includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_atom_phase, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_provider_phase, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_no_atom]
