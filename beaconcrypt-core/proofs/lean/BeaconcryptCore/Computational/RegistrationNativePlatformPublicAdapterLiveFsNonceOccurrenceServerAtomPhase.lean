-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceServerEntryAtoms

/-! An atom-bearing server step retains the actual challenge phase. The proof uses the original encapsulation result and the concrete absent server decapsulation input, preserving the full journal, provider and observed state. Local callback obligations are supplied by the actual compiler and do not become client premises. -/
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

private theorem atom_phase_advance_word (word : Word) (resumed : RustM agreement.AgreementEffect) (final : Frame)
    (successful : advance word resumed = .ok final) : final.word = word := by
  cases resumed with
  | fail error => cases successful
  | div => cases successful
  | ok phase =>
    cases successful
    rfl

private theorem atom_phase_continue_success {Input : Type}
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

private theorem query_atom_phase_advance_word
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
  exact atom_phase_advance_word word (resume reply) final successful

/-- A local server step either retains its prior atom phase or records it through its actual encapsulation callback. -/
theorem server_step_atom_phase
    (implementation : QueryImpl Spec (StateT S (OracleComp targetSpec)))
    (phase : S → Option PqxdhKemIndCca.MlKem768Ciphertext) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (before : S)
    (encapsulation : ∀ request word (returned : Spec.Range (.encapsulate request, word) × S),
      returned ∈ support ((implementation (.encapsulate request, word)).run before) →
        ∀ ciphertext, returned.1 = some (ciphertext, Word.atom) → phase returned.2 = some challenge)
    (decapsulation : ∀ word (returned : Option Word × S),
      returned ∈ support ((implementation (.decapsulate .None, word)).run before) → returned.1 = none)
    (binding : session.RegistrationBinding) (frame final : Frame)
    (held : Retains (.server binding) frame.skeleton)
    (prior : frame.word = .atom → phase before = some challenge)
    (result : RustM Frame × S)
    (preserved : ∀ marker, phase before = some marker → phase result.2 = some marker)
    (supported : result ∈ support ((simulateQ implementation (step frame)).run before))
    (successful : result.1 = .ok final) : final.word = .atom → phase result.2 = some challenge := by
  rcases frame with ⟨skeleton, word⟩
  have from_kept (kept : final.word = word) : final.word = .atom → phase result.2 = some challenge :=
    fun atom => preserved challenge (prior (kept.symm.trans atom))
  cases skeleton with
  | ConvertPublic original =>
    obtain ⟨request, _, called⟩ := atom_phase_continue_success implementation _ _ before result final supported successful
    have kept := query_atom_phase_advance_word implementation _ _ word before result final called successful
    exact from_kept kept
  | ConvertSecret original =>
    change result ∈ support ((simulateQ implementation (do
      let reply ← (Spec.query (.convertSecret .LocalIdentity, word) : OracleComp Spec Bool)
      pure (advance word ((⟨setKem original.state zero⟩ : agreement.SecretConversionPending).resume reply)))).run before) at supported
    have kept := query_atom_phase_advance_word implementation _ _ word before result final supported successful
    exact from_kept kept
  | GenerateEphemeral original =>
    change result ∈ support ((simulateQ implementation (do
      let reply ← (Spec.query (.generate .ServerEphemeral, word) : OracleComp Spec (core.option.Option (Array U8 32#usize)))
      pure (advance word ((⟨setKem original.state zero⟩ : agreement.EphemeralPending).resume reply)))).run before) at supported
    have kept := query_atom_phase_advance_word implementation _ _ word before result final supported successful
    exact from_kept kept
  | Encapsulate original =>
    obtain ⟨request, _, called⟩ := atom_phase_continue_success implementation _ _ before result final supported successful
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨⟨reply, reached⟩, queried, returned⟩ := called
    cases reply with
    | none =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst result
      have kept := atom_phase_advance_word word _ final successful
      exact from_kept kept
    | some actual =>
      rcases actual with ⟨ciphertext, actualWord⟩
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst result
      have kept := atom_phase_advance_word actualWord _ final successful
      intro atom
      have same : actualWord = .atom := kept.symm.trans atom
      exact encapsulation request word (some (ciphertext, actualWord), reached) queried ciphertext
        (congrArg (fun returnedWord => some (ciphertext, returnedWord)) same)
  | Decapsulate original =>
    have absent := server_decapsulation_absent binding (⟨setKem original.state zero⟩ : agreement.DecapsulationPending) held
    simp only [step, absent, continueWith, simulateQ_bind, simulateQ_spec_query,
      StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, reached⟩, queried, returned⟩ := supported
    have absentReply := decapsulation word (reply, reached) queried
    change reply = none at absentReply
    subst reply
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
    subst result
    have kept := atom_phase_advance_word word _ final successful
    exact from_kept kept
  | Dh original =>
    obtain ⟨request, _, called⟩ := atom_phase_continue_success implementation _ _ before result final supported successful
    have kept := query_atom_phase_advance_word implementation _ _ word before result final called successful
    exact from_kept kept
  | RootKdf original =>
    obtain ⟨request, _, called⟩ := atom_phase_continue_success implementation _ _ before result final supported successful
    have kept := query_atom_phase_advance_word implementation _ _ word before result final called successful
    exact from_kept kept
  | Rejected aborted | ServerComplete completed | BeaconComplete completed =>
    simp only [step, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    cases successful
    exact prior
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- An actual atom-bearing encapsulation result records the same challenge phase in its reached provider. -/
theorem actual_server_encapsulation_atom_phase
    (request : core.option.Option (Array U8 1184#usize)) (word : Word) (before : State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range (.encapsulate request, word) ×
      State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.old setup checks representation seed selected pairs
      publicKey challenge exposed (.encapsulate request, word)).run before))
    (ciphertext : Array U8 1088#usize) (atom : result.1 = some (ciphertext, Word.atom)) :
    result.2.1.2.1.2 = some challenge := by
  cases request with
  | none =>
    simp only [Component.ServerAccept.old, StateT.run_bind, Component.ServerAccept.journal_run,
      pure_bind, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server] at supported
    subst result
    cases atom
  | some key =>
    by_cases accepted : checks.kemKey (RegistrationRootInput.pqKey key)
    · simp only [Component.ServerAccept.old, StateT.run_bind, Component.ServerAccept.journal_run,
        pure_bind, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server] at supported
      erw [ite_eq_left accepted] at supported
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate] at supported
      erw [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at supported
      obtain ⟨actual, queried, rfl⟩ := supported
      have wordAtom : actual.1.2 = Word.atom := congrArg Prod.snd (Option.some.inj atom)
      have origin := component_encap_atom setup selected pairs publicKey
        (RegistrationRootInput.pqKey key) challenge exposed _ actual queried wordAtom
      exact origin.2.2.2
    · simp only [Component.ServerAccept.old, StateT.run_bind, Component.ServerAccept.journal_run,
        pure_bind, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server] at supported
      erw [ite_eq_right accepted] at supported
      subst result
      cases atom

/-- The real server compiler returns None for its actual absent decapsulation input in every phase. -/
theorem actual_server_decapsulation_none (word : Word) (before : State n source P KemSK)
    (result : Option Word × State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.old setup checks representation seed selected pairs
      publicKey challenge exposed (.decapsulate .None, word)).run before)) : result.1 = none := by
  simp only [Component.ServerAccept.old, StateT.run_bind, Component.ServerAccept.journal_run,
    pure_bind, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server] at supported
  subst result
  rfl

/-- All actual ordinary step callbacks internally supply the atom/phase invariant on the SAME complete result. -/
theorem actual_server_step_atom_phase (binding : session.RegistrationBinding) (frame final : Frame)
    (held : Retains (.server binding) frame.skeleton) (before : State n source P KemSK)
    (prior : frame.word = .atom → before.1.2.1.2 = some challenge)
    (result : RustM Frame × State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed)
      (step frame)).run before)) (successful : result.1 = .ok final) :
    final.word = .atom → result.2.1.2.1.2 = some challenge := by
  refine server_step_atom_phase _ (fun state : State n source P KemSK => state.1.2.1.2) challenge before
    (fun request word returned queried ciphertext atom =>
      actual_server_encapsulation_atom_phase setup checks representation seed selected pairs publicKey challenge exposed
        request word before returned queried ciphertext atom)
    (fun word returned queried =>
      actual_server_decapsulation_none setup checks representation seed selected pairs publicKey challenge exposed
        word before returned queried)
    binding frame final held prior result ?_ supported successful
  have lifetime := service_owner_provider_program
    (Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed)
    (server_old_owner_provider_lifetime setup checks representation seed selected pairs publicKey challenge exposed)
    (step frame) before result supported
  exact lifetime.2.2

/-- The observed original old-driver step retains the SAME atom/challenge association with its full observations/state. -/
theorem observed_server_step_atom_phase (rootIndex : Nat) (binding : session.RegistrationBinding)
    (frame final : Frame) (held : Retains (.server binding) frame.skeleton)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (prior : frame.word = .atom → before.2.1.2.1.2 = some challenge)
    (result : RustM Frame × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ
      (fun query => Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed
        rootIndex (.inr query)) (step frame)).run before)) (successful : result.1 = .ok final) :
    final.word = .atom → result.2.2.1.2.1.2 = some challenge := by
  apply server_step_atom_phase _ (fun state : List (Option CellService.Handle) × State n source P KemSK =>
    state.2.1.2.1.2) challenge before _ _ binding frame final held prior result _ supported successful
  · intro request word returned queried ciphertext atom
    change returned ∈ support ((fun original => (original.1, (before.1, original.2))) <$>
      (Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed
        (.encapsulate request, word)).run before.2) at queried
    rw [support_map] at queried
    obtain ⟨original, originalSupported, rfl⟩ := queried
    exact actual_server_encapsulation_atom_phase setup checks representation seed selected pairs publicKey challenge exposed
      request word before.2 original originalSupported ciphertext atom
  · intro word returned queried
    change returned ∈ support ((fun original => (original.1, (before.1, original.2))) <$>
      (Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed
        (.decapsulate .None, word)).run before.2) at queried
    rw [support_map] at queried
    obtain ⟨original, originalSupported, rfl⟩ := queried
    exact actual_server_decapsulation_none setup checks representation seed selected pairs publicKey challenge exposed
      word before.2 original originalSupported
  · have lifetime := observed_owner_provider_program
      (fun query => Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed
        rootIndex (.inr query))
      (fun query entering returned queried => server_driver_owner_provider_lifetime setup checks representation seed
        selected pairs publicKey challenge exposed rootIndex (.inr query) entering returned queried)
      (step frame) before result supported
    exact lifetime.2.2
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence






/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_step_atom_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_step_atom_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_encapsulation_atom_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_encapsulation_atom_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_decapsulation_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_decapsulation_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_step_atom_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_step_atom_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_step_atom_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_step_atom_phase

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_step_atom_phase includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_decapsulation_absent]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_encapsulation_atom_phase includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_encap_atom]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_decapsulation_none includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.journal_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_step_atom_phase includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_step_atom_phase, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_encapsulation_atom_phase, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_owner_provider_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_step_atom_phase includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_step_atom_phase, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_encapsulation_atom_phase, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.actual_server_decapsulation_none, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_owner_provider_program]
