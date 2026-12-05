-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceTokenBuild

/-! The unfiltered selected-seal journal prepends the actual queried nonce and tests reuse in the entering selected list. Known calls retain the selected entry and the separate outer flag. These exact source facts add no nonce condition to a client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys (SourceState Spec KnownCall)

/-- The actual starting selected source has an empty seal nonce journal. -/
theorem nonce_initial_journal : AdaptiveCtxDynamicKnownKeys.initialSource.selected.1.usedNonces = [] := rfl

/-- The original selected after pipeline keeps the suffix cache and other entries, installs the reached ROM cache and prepends this actual nonce. -/
theorem nonce_selected_after_fields (before : SourceState) (input : CtxSealInput)
    (record : CtxRomRecord) (cache : CtxRO.QueryCache) :
    let after := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before input record cache
    after.selected.1.usedNonces = input.nonce :: before.selected.1.usedNonces ∧
      after.selected.2 = before.selected.2 ∧ after.others = before.others ∧ after.cache = cache :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A selected seal tests the entering list, then installs its actual returned record/cache and sticky flag. -/
theorem nonce_selected_seal_journal (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (input : CtxSealInput) (before : SourceState × Bool)
    (result : Spec.Range (.inl (.inl (.inr (.inr input)))) × (SourceState × Bool))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
      decode crypto key (.inl (.inl (.inr (.inr input))))).run before)) :
    result.2.1.selected.1.usedNonces = input.nonce :: before.1.selected.1.usedNonces ∧
      result.2.2 = (before.2 || decide (input.nonce ∈ before.1.selected.1.usedNonces)) ∧
      result.2.1.others = before.1.others ∧ result.2.1.selected.2 = before.1.selected.2 := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered,
    RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component,
    RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.stamp,
    RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.reused,
    StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The false-flag condition is exactly entering false plus this queried nonce absent before the seal. -/
theorem nonce_selected_flag_false_iff (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (input : CtxSealInput) (before : SourceState × Bool)
    (result : Spec.Range (.inl (.inl (.inr (.inr input)))) × (SourceState × Bool))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
      decode crypto key (.inl (.inl (.inr (.inr input))))).run before)) :
    result.2.2 = false ↔ before.2 = false ∧ input.nonce ∉ before.1.selected.1.usedNonces := by
  rw [(nonce_selected_seal_journal decode crypto key input before result supported).2.1]
  simp

/-- A known-key call updates its actual other entry/cache while retaining the selected entry and outer flag. -/
theorem nonce_known_journal (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (known : KnownCall) (before : SourceState × Bool)
    (result : Spec.Range (.inr known) × (SourceState × Bool))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
      decode crypto key (.inr known)).run before)) :
    result.2.1.selected = before.1.selected ∧ result.2.2 = before.2 := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered,
    RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component,
    RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.stamp,
    RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.reused,
    AdaptiveCtxDynamicKnownKeys.sourceImpl, StateT.run, bind_pure_comp, Functor.map_map, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  exact ⟨rfl, by simp⟩
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_initial_journal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_initial_journal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_selected_after_fields' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_selected_after_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_selected_seal_journal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_selected_seal_journal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_selected_flag_false_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_selected_flag_false_iff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_known_journal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_known_journal

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_initial_journal excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_selected_after_fields excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_selected_seal_journal includes [support_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_selected_flag_false_iff includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_selected_seal_journal]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_known_journal includes [support_map]
