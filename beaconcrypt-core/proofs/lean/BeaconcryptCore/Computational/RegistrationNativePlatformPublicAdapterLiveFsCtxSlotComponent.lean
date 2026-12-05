-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotKnown
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource

/-! The authorized unchecked CTX component runs the literal Known compiler. Selected sealing performs the actual functional seal and full journal update without nonce admission; all other queries remain the original real source. Every counter, history and shared cache is retained. These local algebraic interfaces add no reuse flag or caller freshness condition. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open CtxRomAuth AdaptiveCtxReceive

/-- The exact existing unchecked selected component uses the existing internal known-history allocator and complete source carrier. -/
noncomputable def source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    QueryImpl Known.Spec (StateT (Nat × AdaptiveCtxDynamicKnownKeys.SourceState) ProbComp) :=
  ((RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component decode crypto key).mapStateTBase
    Known.compiler).flattenStateT

/-- A literal selected request retains the allocator counter and the entire actual component reply and source poststate. -/
theorem selected_run (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : ReceiveSpec.Domain) (next : Nat) (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (source decode crypto key (.inl query)).run (next, state) =
      (fun result => (result.1, (next, result.2))) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component decode crypto key (.inl query)).run state := by
  change (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component decode crypto key)
      (do let answer ← AdaptiveCtxDynamicKnownKeys.Spec.query (.inl query)
          pure (answer, next))).run state = _
  simp

/-- Every ordinary known request keeps the original literal KnownCall reply/full state and advances only the fresh internal index. -/
theorem known_run (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (known : Known.Input) (next : Nat) (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (source decode crypto key (.inr known)).run (next, state) =
      (fun result => (result.1, (next + 1, result.2))) <$>
        (AdaptiveCtxDynamicKnownKeys.sourceImpl true decode crypto key
          (.inr ⟨next, known.key, known.decode, known.request⟩)).run state := by
  change (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component decode crypto key)
      (do let answer ← AdaptiveCtxDynamicKnownKeys.Spec.query
            (.inr ⟨next, known.key, known.decode, known.request⟩)
          pure (answer, next + 1))).run state = _
  simp [RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component]

/-- The component changes only the selected seal branch; every concrete nonseal query has its exact old complete source computation. -/
theorem nonseal_eq (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : Known.Spec.Domain)
    (notSeal : ∀ input, query ≠ .inl (.inl (.inr (.inr input)))) :
    source decode crypto key query = Known.source true decode crypto key query := by
  funext before
  change (source decode crypto key query).run before = (Known.source true decode crypto key query).run before
  rcases before with ⟨next, state⟩
  rcases query with ((coin | (hash | input)) | raw) | known
  · rw [selected_run, Known.selected_run]
    rfl
  · rw [selected_run, Known.selected_run]
    rfl
  · exact False.elim (notSeal input rfl)
  · rw [selected_run, Known.selected_run]
    rfl
  · rw [known_run, Known.known_run]

/-- Every selected seal executes the actual functional AEAD and single commitment hash with complete returned history/cache, without a nonce premise. -/
theorem selected_seal_run (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (input : CtxSealInput) (next : Nat) (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (source decode crypto key (.inl (.inl (.inr (.inr input))))).run (next, state) =
      (fun result => (some result.1, (next,
        RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after state input result.1 result.2))) <$>
        (simulateQ ctxRandomOracle (ctxSeal crypto key input)).run state.cache := by
  rw [selected_run]
  have law := RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component_seal decode crypto key input state
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall, simulateQ_spec_query] at law
  rw [law]
  simp only [Functor.map_map]

/-- Every actual component query preserves pristine future known histories, independently of selected nonce reuse and byte aliases. -/
theorem source_preserves (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : Known.Spec.Domain) (before : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (untouched : Known.Untouched before)
    (result : Known.Spec.Range query × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((source decode crypto key query).run before)) :
    Known.Untouched result.2 := by
  rcases before with ⟨next, state⟩
  by_cases selected : ∃ input, query = .inl (.inl (.inr (.inr input)))
  · obtain ⟨input, rfl⟩ := selected
    rw [selected_seal_run, support_map] at supported
    obtain ⟨raw, _reached, rfl⟩ := supported
    intro index above
    exact untouched index above
  · rw [nonseal_eq decode crypto key query (fun input equality => selected ⟨input, equality⟩)] at supported
    exact Known.source_preserves true decode crypto key query (next, state) untouched result supported

/-- The component run derives every future-entry invariant from the literal initial source throughout an arbitrary adaptive program. -/
theorem program_untouched (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    {A : Type} (work : OracleComp Known.Spec A) :
    ∀ result ∈ support ((simulateQ (source decode crypto key) work).run
      (0, AdaptiveCtxDynamicKnownKeys.initialSource)), Known.Untouched result.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query (source decode crypto key) Known.Untouched
    (source_preserves decode crypto key) work (0, AdaptiveCtxDynamicKnownKeys.initialSource) Known.initial_untouched

/-- Every next known slot is genuinely untouched on actual initialized component support; no known-key or nonce inequality is a caller input. -/
theorem next_entry (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    {A : Type} (work : OracleComp Known.Spec A)
    (result : A × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (source decode crypto key) work).run
      (0, AdaptiveCtxDynamicKnownKeys.initialSource))) :
    result.2.2.others result.2.1 = AdaptiveCtxSharedModes.initialEntry :=
  program_untouched decode crypto key work result supported result.2.1 (Nat.le_refl _)

/-- Every adaptive compiled component run retains the complete final counter and source state under the exact existing nested-to-flat tuple map. -/
theorem program_run (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    {A : Type} (work : OracleComp Known.Spec A) (next : Nat) (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (source decode crypto key) work).run (next, state) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component decode crypto key)
          ((simulateQ Known.compiler work).run next)).run state := by
  unfold source
  rw [OracleComp.simulateQ_flattenStateT_run, ← QueryImpl.simulateQ_mapStateTBase_run]
  simp only [bind_pure_comp]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.selected_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.selected_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.known_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.known_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.nonseal_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.nonseal_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.selected_seal_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.selected_seal_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_preserves

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.program_untouched' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.program_untouched

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.next_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.next_entry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.program_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.compiler]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.selected_seal_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component_seal]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.selected_seal_run excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_fresh,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_repeat]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.program_untouched includes [
  OracleComp.simulateQ_run_preserves_inv_of_query,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.initial_untouched]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.program_run includes [
  OracleComp.simulateQ_flattenStateT_run,
  QueryImpl.simulateQ_mapStateTBase_run]
