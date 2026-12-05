-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceRootRole

/-! Actual server callbacks cannot return a new atom after the provider phase is present. The original journal/server/provider composition internally supplies the local reply conditions. Full observed step results retain phase and role metadata together, with no final caller nonce, role or source certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame Spec step continueWith advance zero)
open RegistrationNativePlatformPublicAdapterArchivalCandidateFrame (setKem)
open RegistrationAgreementExecutor (Retains)
variable {S J : Type} {targetSpec : OracleSpec J}

/-- Two local actual callback facts used only inside a server-stage induction. -/
def ServerRepliesNoAtom (implementation : QueryImpl Spec (StateT S (OracleComp targetSpec))) (before : S) : Prop :=
  (∀ request word (result : Spec.Range (.encapsulate request, word) × S),
    result ∈ support ((implementation (.encapsulate request, word)).run before) →
      ∀ ciphertext, result.1 ≠ some (ciphertext, Word.atom)) ∧
  (∀ word (result : Option Word × S),
    result ∈ support ((implementation (.decapsulate .None, word)).run before) → result.1 = none)

private theorem advance_word (word : Word) (resumed : RustM agreement.AgreementEffect) (final : Frame)
    (successful : advance word resumed = .ok final) : final.word = word := by
  cases resumed with
  | fail error => cases successful
  | div => cases successful
  | ok phase =>
    cases successful
    rfl

private theorem continue_state_success {Input : Type}
    (implementation : QueryImpl Spec (StateT S (OracleComp targetSpec)))
    (getter : RustM Input) (next : Input → OracleComp Spec (RustM Frame)) (before : S)
    (result : RustM Frame × S) (final : Frame)
    (supported : result ∈ support ((simulateQ implementation (continueWith getter next)).run before))
    (successful : result.1 = .ok final) :
    ∃ input, getter = .ok input ∧ result ∈ support ((simulateQ implementation (next input)).run before) := by
  cases getter with
  | fail error =>
    simp only [continueWith, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    cases successful
  | div =>
    simp only [continueWith, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    cases successful
  | ok input => exact ⟨input, rfl, supported⟩

private theorem query_advance_word
    (implementation : QueryImpl Spec (StateT S (OracleComp targetSpec))) (query : Spec.Domain)
    (resume : Spec.Range query → RustM agreement.AgreementEffect) (word : Word) (before : S)
    (result : RustM Frame × S) (final : Frame)
    (supported : result ∈ support ((simulateQ implementation (do
      let reply ← (Spec.query query : OracleComp Spec (Spec.Range query))
      pure (advance word (resume reply)))).run before))
    (successful : result.1 = .ok final) : final.word = word := by
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, mem_support_bind_iff] at supported
  obtain ⟨⟨reply, reached⟩, _, returned⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact advance_word word (resume reply) final successful

/-- A server-role step cannot create an atom when its actual callbacks satisfy these internally owed facts. -/
theorem server_step_no_atom
    (implementation : QueryImpl Spec (StateT S (OracleComp targetSpec))) (before : S)
    (callbacks : ServerRepliesNoAtom implementation before) (binding : session.RegistrationBinding)
    (frame final : Frame) (held : Retains (.server binding) frame.skeleton) (literal : frame.word ≠ .atom)
    (result : RustM Frame × S)
    (supported : result ∈ support ((simulateQ implementation (step frame)).run before))
    (successful : result.1 = .ok final) : final.word ≠ .atom := by
  rcases frame with ⟨skeleton, word⟩
  cases skeleton with
  | ConvertPublic original =>
    obtain ⟨request, _, called⟩ := continue_state_success implementation _ _ before result final supported successful
    have kept := query_advance_word implementation _ _ word before result final called successful
    exact fun atom => literal (kept.symm.trans atom)
  | ConvertSecret original =>
    change result ∈ support ((simulateQ implementation (do
      let reply ← (Spec.query (.convertSecret .LocalIdentity, word) : OracleComp Spec Bool)
      pure (advance word ((⟨setKem original.state zero⟩ : agreement.SecretConversionPending).resume reply)))).run before) at supported
    have kept := query_advance_word implementation _ _ word before result final supported successful
    exact fun atom => literal (kept.symm.trans atom)
  | GenerateEphemeral original =>
    change result ∈ support ((simulateQ implementation (do
      let reply ← (Spec.query (.generate .ServerEphemeral, word) : OracleComp Spec (core.option.Option (Array U8 32#usize)))
      pure (advance word ((⟨setKem original.state zero⟩ : agreement.EphemeralPending).resume reply)))).run before) at supported
    have kept := query_advance_word implementation _ _ word before result final supported successful
    exact fun atom => literal (kept.symm.trans atom)
  | Encapsulate original =>
    obtain ⟨request, _, called⟩ := continue_state_success implementation _ _ before result final supported successful
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨⟨reply, reached⟩, queried, returned⟩ := called
    cases reply with
    | none =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst result
      have kept := advance_word word _ final successful
      exact fun atom => literal (kept.symm.trans atom)
    | some actual =>
      rcases actual with ⟨ciphertext, actualWord⟩
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst result
      have kept := advance_word actualWord _ final successful
      intro atom
      have same : actualWord = .atom := kept.symm.trans atom
      exact (callbacks.1 request word (some (ciphertext, actualWord), reached) queried ciphertext)
        (congrArg (fun returnedWord => some (ciphertext, returnedWord)) same)
  | Decapsulate original =>
    have absent := server_decapsulation_absent binding (⟨setKem original.state zero⟩ : agreement.DecapsulationPending) held
    simp only [step, absent, continueWith, simulateQ_bind, simulateQ_spec_query,
      StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, reached⟩, queried, returned⟩ := supported
    have absentReply := callbacks.2 word (reply, reached) queried
    change reply = none at absentReply
    subst reply
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
    subst result
    have kept := advance_word word _ final successful
    exact fun atom => literal (kept.symm.trans atom)
  | Dh original =>
    obtain ⟨request, _, called⟩ := continue_state_success implementation _ _ before result final supported successful
    have kept := query_advance_word implementation _ _ word before result final called successful
    exact fun atom => literal (kept.symm.trans atom)
  | RootKdf original =>
    obtain ⟨request, _, called⟩ := continue_state_success implementation _ _ before result final supported successful
    have kept := query_advance_word implementation _ _ word before result final called successful
    exact fun atom => literal (kept.symm.trans atom)
  | Rejected aborted | ServerComplete completed | BeaconComplete completed =>
    simp only [step, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    cases successful
    exact literal
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- Actual server translation internally supplies both local reply facts after the provider phase is present. -/
theorem actual_server_replies_no_atom (marker : MlKem768Ciphertext) (before : State n source P KemSK)
    (present : before.1.2.1.2 = some marker) :
    ServerRepliesNoAtom
      (Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed) before := by
  constructor
  · intro request word result supported ciphertext rooted
    cases request with
    | none =>
      simp only [Component.ServerAccept.old, StateT.run_bind, Component.ServerAccept.journal_run,
        pure_bind, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server] at supported
      subst result
      cases rooted
    | some key =>
      by_cases accepted : checks.kemKey (RegistrationRootInput.pqKey key)
      · simp only [Component.ServerAccept.old, StateT.run_bind, Component.ServerAccept.journal_run,
          pure_bind, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server] at supported
        erw [ite_eq_left accepted] at supported
        simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate] at supported
        erw [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at supported
        obtain ⟨actual, queried, rfl⟩ := supported
        have wordAtom : actual.1.2 = Word.atom := congrArg Prod.snd (Option.some.inj rooted)
        have origin := component_encap_atom setup selected pairs publicKey
          (RegistrationRootInput.pqKey key) challenge exposed _ actual queried wordAtom
        have empty : before.1.2.1.2 = none := origin.2.1
        rw [present] at empty
        cases empty
      · simp only [Component.ServerAccept.old, StateT.run_bind, Component.ServerAccept.journal_run,
          pure_bind, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server] at supported
        erw [ite_eq_right accepted] at supported
        subst result
        cases rooted
  · intro word result supported
    simp only [Component.ServerAccept.old, StateT.run_bind, Component.ServerAccept.journal_run,
      pure_bind, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server] at supported
    subst result
    rfl

/-- The SAME real server step cannot produce an atom after the existing provider phase has been consumed. -/
theorem actual_server_step_no_atom (marker : MlKem768Ciphertext) (before : State n source P KemSK)
    (present : before.1.2.1.2 = some marker) (binding : session.RegistrationBinding)
    (frame final : Frame) (held : Retains (.server binding) frame.skeleton) (literal : frame.word ≠ .atom)
    (result : RustM Frame × State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed)
      (step frame)).run before)) (successful : result.1 = .ok final) : final.word ≠ .atom :=
  server_step_no_atom _ before
    (actual_server_replies_no_atom setup checks representation seed selected pairs publicKey challenge exposed marker before present)
    binding frame final held literal result supported successful
open RegistrationNativePlatformPublicAdapterLiveFsCellService

/-- The same actual step couples literal word, persistent phase and its internally retained server binding. -/
theorem actual_server_step_phase_literal (marker : MlKem768Ciphertext) (before : State n source P KemSK)
    (present : before.1.2.1.2 = some marker) (binding : session.RegistrationBinding)
    (frame final : Frame) (held : Retains (.server binding) frame.skeleton) (literal : frame.word ≠ .atom)
    (result : RustM Frame × State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed)
      (step frame)).run before)) (successful : result.1 = .ok final) :
    final.word ≠ .atom ∧ result.2.1.2.1.2 = some marker ∧ Retains (.server binding) final.skeleton := by
  refine ⟨actual_server_step_no_atom setup checks representation seed selected pairs publicKey challenge exposed
    marker before present binding frame final held literal result supported successful, ?_, ?_⟩
  · have lifetime := service_owner_provider_program
      (Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed)
      (server_old_owner_provider_lifetime setup checks representation seed selected pairs publicKey challenge exposed)
      (step frame) before result supported
    exact lifetime.2.2 marker present
  · exact interpreted_word_step_binding _ (.server binding) frame final held before result supported successful

/-- Original observed old-driver callbacks inherit the SAME concrete no-atom replies without dropping observations. -/
theorem observed_server_replies_no_atom (rootIndex : Nat) (marker : MlKem768Ciphertext)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (present : before.2.1.2.1.2 = some marker) :
    ServerRepliesNoAtom
      (fun query => Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed
        rootIndex (.inr query)) before := by
  have actual := actual_server_replies_no_atom setup checks representation seed selected pairs publicKey challenge exposed
    marker before.2 present
  constructor
  · intro request word result supported ciphertext rooted
    change result ∈ support ((fun original => (original.1, (before.1, original.2))) <$>
      (Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed
        (.encapsulate request, word)).run before.2) at supported
    rw [support_map] at supported
    obtain ⟨original, originalSupported, rfl⟩ := supported
    exact actual.1 request word original originalSupported ciphertext rooted
  · intro word result supported
    change result ∈ support ((fun original => (original.1, (before.1, original.2))) <$>
      (Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed
        (.decapsulate .None, word)).run before.2) at supported
    rw [support_map] at supported
    obtain ⟨original, originalSupported, rfl⟩ := supported
    exact actual.2 word original originalSupported

/-- Full observed server-step transport supplies literal/phase/role together for the next actual driver stage. -/
theorem observed_server_step_phase_literal (rootIndex : Nat) (marker : MlKem768Ciphertext)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (present : before.2.1.2.1.2 = some marker) (binding : session.RegistrationBinding)
    (frame final : Frame) (held : Retains (.server binding) frame.skeleton) (literal : frame.word ≠ .atom)
    (result : RustM Frame × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ
      (fun query => Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed
        rootIndex (.inr query)) (step frame)).run before)) (successful : result.1 = .ok final) :
    final.word ≠ .atom ∧ result.2.2.1.2.1.2 = some marker ∧ Retains (.server binding) final.skeleton := by
  refine ⟨server_step_no_atom _ before
    (observed_server_replies_no_atom setup checks representation seed selected pairs publicKey challenge exposed
      rootIndex marker before present) binding frame final held literal result supported successful, ?_, ?_⟩
  · have lifetime := observed_owner_provider_program
      (fun query => Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed
        rootIndex (.inr query))
      (fun query entering returned queried => server_driver_owner_provider_lifetime setup checks representation seed
        selected pairs publicKey challenge exposed rootIndex (.inr query) entering returned queried)
      (step frame) before result supported
    exact lifetime.2.2 marker present
  · exact interpreted_word_step_binding _ (.server binding) frame final held before result supported successful
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ServerRepliesNoAtom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ServerRepliesNoAtom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_step_no_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_step_no_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_replies_no_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_replies_no_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_step_no_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_step_no_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_step_phase_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_step_phase_literal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_replies_no_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_replies_no_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_step_phase_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_step_phase_literal

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ServerRepliesNoAtom excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_step_no_atom includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_decapsulation_absent]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_replies_no_atom includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_encap_atom]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_step_no_atom includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_replies_no_atom, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_step_no_atom]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_step_phase_literal includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_step_no_atom, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_step_binding, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_owner_provider_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_replies_no_atom includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_replies_no_atom]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_step_phase_literal includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_replies_no_atom, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_step_binding, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_owner_provider_program]
