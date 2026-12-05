-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceConsumedToken

/-! The actual unfiltered source keeps its selected nonce journal on every non-seal query. A local selected-seal syntax budget will be discharged by physical/controller execution; it is never an extra condition on the final client, and the complete original source result is retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys (SourceState Spec)

/-- Exactly the selected-key seal arm; known-key calls remain outside this class even if bytes alias. -/
def selectedSealQuery : Spec.Domain → Bool
  | .inl (.inl (.inr (.inr _))) => true
  | _ => false

private theorem local_nonseal_nonce_frame (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : ReceiveSpec.Domain) (before : AdaptiveCtxSharedModes.Entry)
    (notSeal : selectedSealQuery (.inl query) = false)
    (result : ReceiveSpec.Range query × AdaptiveCtxSharedModes.Entry)
    (supported : result ∈ support ((AdaptiveCtxSharedModes.localImpl true decode crypto key query).run before)) :
    result.2.1.usedNonces = before.1.usedNonces := by
  simp only [AdaptiveCtxSharedModes.localImpl, ite_true, StateT.run,
    bind_pure_comp, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  cases query with
  | inl shared =>
    cases shared with
    | inl coin =>
      simp only [AdaptiveCtxSharedHash.localImpl, bind_pure_comp, support_map] at actualSupported
      obtain ⟨reply, _, rfl⟩ := actualSupported
      rfl
    | inr operation =>
      cases operation with
      | inl hash =>
        simp only [AdaptiveCtxSharedHash.localImpl, bind_pure_comp, support_map] at actualSupported
        obtain ⟨reply, _, rfl⟩ := actualSupported
        rfl
      | inr input => simp [selectedSealQuery] at notSeal
  | inr raw =>
    simp only [AdaptiveCtxSharedHash.localImpl, AdaptiveCtxSharedHash.localRaw] at actualSupported
    split at actualSupported
    next =>
      simp only [support_pure, Set.mem_singleton_iff] at actualSupported
      subst actual
      rfl
    next =>
      simp only [bind_pure_comp, support_map] at actualSupported
      obtain ⟨reply, _, rfl⟩ := actualSupported
      rfl

/-- Every actual nonselected-seal query keeps the selected journal and outer flag, with its full source result. -/
theorem nonce_nonseal_query_frame (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : Spec.Domain) (before : SourceState × Bool) (notSeal : selectedSealQuery query = false)
    (result : Spec.Range query × (SourceState × Bool))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
      decode crypto key query).run before)) :
    result.2.1.selected.1.usedNonces = before.1.selected.1.usedNonces ∧ result.2.2 = before.2 := by
  cases query with
  | inr known =>
    have frame := nonce_known_journal decode crypto key known before result supported
    exact ⟨congrArg (fun entry => entry.1.usedNonces) frame.1, frame.2⟩
  | inl query =>
    have flag : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.reused (.inl query) before.1 = false := by
      cases query with
      | inl shared =>
        cases shared with
        | inl coin => rfl
        | inr operation =>
          cases operation with
          | inl hash => rfl
          | inr input => simp [selectedSealQuery] at notSeal
      | inr raw => rfl
    have component : (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
        decode crypto key (.inl query)).run before.1 =
        (AdaptiveCtxDynamicKnownKeys.sourceImpl true decode crypto key (.inl query)).run before.1 := by
      cases query with
      | inl shared =>
        cases shared with
        | inl coin => rfl
        | inr operation =>
          cases operation with
          | inl hash => rfl
          | inr input => simp [selectedSealQuery] at notSeal
      | inr raw => rfl
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered,
      StateT.run, support_map] at supported
    obtain ⟨actual, actualSupported, rfl⟩ := supported
    change actual ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
      decode crypto key (.inl query)).run before.1) at actualSupported
    rw [component] at actualSupported
    simp only [AdaptiveCtxDynamicKnownKeys.sourceImpl, StateT.run, bind_pure_comp, support_map] at actualSupported
    obtain ⟨resolved, resolvedSupported, rfl⟩ := actualSupported
    have original := interpreted_full_result_support AdaptiveCtxSharedHash.hashImpl _ before.1.cache resolved resolvedSupported
    have journal := local_nonseal_nonce_frame decode crypto key query before.1.selected notSeal resolved.1 original
    exact ⟨journal, by simp [RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.stamp, flag]⟩

private theorem nonce_budget_step (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : Spec.Domain) (remaining : Nat)
    (permitted : ¬ selectedSealQuery query = true ∨ 0 < remaining) (capacity : remaining ≤ 1)
    (before : SourceState × Bool) (empty : remaining = 1 → before.1.selected.1.usedNonces = [])
    (clear : before.2 = false) (result : Spec.Range query × (SourceState × Bool))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
      decode crypto key query).run before)) :
    result.2.2 = false ∧
      ((if selectedSealQuery query = true then remaining - 1 else remaining) = 1 →
        result.2.1.selected.1.usedNonces = []) := by
  by_cases marked : selectedSealQuery query = true
  · have positive : 0 < remaining := permitted.resolve_left (by simpa using marked)
    have one : remaining = 1 := by omega
    subst remaining
    refine ⟨?_, by simp [marked]⟩
    cases query with
    | inr known => simp [selectedSealQuery] at marked
    | inl selected =>
      cases selected with
      | inr raw => simp [selectedSealQuery] at marked
      | inl shared =>
        cases shared with
        | inl coin => simp [selectedSealQuery] at marked
        | inr operation =>
          cases operation with
          | inl hash => simp [selectedSealQuery] at marked
          | inr input =>
            exact (nonce_selected_flag_false_iff decode crypto key input before result supported).2
              ⟨clear, by simp [empty rfl]⟩
  · have unmarked : selectedSealQuery query = false := by simpa using marked
    have frame := nonce_nonseal_query_frame decode crypto key query before unmarked result supported
    refine ⟨frame.2.trans clear, ?_⟩
    intro stillOne
    rw [ite_eq_right marked] at stillOne
    rw [frame.1]
    exact empty stillOne

/-- A local remaining syntax budget of at most one selected seal prevents the actual unfiltered flag from becoming true. -/
theorem nonce_single_seal_program {A : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp Spec A) (remaining : Nat)
    (bounded : work.IsQueryBoundP (fun query => selectedSealQuery query = true) remaining)
    (capacity : remaining ≤ 1) (before : SourceState × Bool)
    (empty : remaining = 1 → before.1.selected.1.usedNonces = []) (clear : before.2 = false)
    (result : A × (SourceState × Bool))
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key) work).run before)) :
    result.2.2 = false := by
  induction work using OracleComp.inductionOn generalizing remaining before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact clear
  | query_bind query rest ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, reached⟩, queried, continued⟩ := supported
    have next := nonce_budget_step decode crypto key query remaining bounded.1 capacity before empty clear
      (reply, reached) queried
    exact ih reply (if selectedSealQuery query = true then remaining - 1 else remaining) (bounded.2 reply)
      (by split <;> omega) reached next.2 next.1 result continued

/-- Literal empty-source initialization supplies the source side internally once actual syntax supplies its single-seal bound. -/
theorem nonce_single_seal_initial {A : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp Spec A)
    (bounded : work.IsQueryBoundP (fun query => selectedSealQuery query = true) 1)
    (result : A × (SourceState × Bool))
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key) work).run
        (AdaptiveCtxDynamicKnownKeys.initialSource, false))) :
    result.2.2 = false :=
  nonce_single_seal_program decode crypto key work 1 bounded (by omega)
    (AdaptiveCtxDynamicKnownKeys.initialSource, false) (fun _ => nonce_initial_journal) rfl result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.selectedSealQuery' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.selectedSealQuery
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_nonseal_query_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_nonseal_query_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_single_seal_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_single_seal_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_single_seal_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_single_seal_initial

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.selectedSealQuery excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_nonseal_query_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_known_journal, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_full_result_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_single_seal_program includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_nonseal_query_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_selected_flag_false_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_single_seal_initial includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_single_seal_program, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_initial_journal]
