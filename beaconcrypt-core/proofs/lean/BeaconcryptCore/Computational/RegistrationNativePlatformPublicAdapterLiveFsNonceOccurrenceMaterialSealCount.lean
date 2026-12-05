-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceDeriveProgress

/-! The actual material seal and history-index compiler make one selected seal for hidden material and zero for known material, even when bytes alias. The original counter, optional reply and full source state are retained. These are local call facts; the whole physical/controller count remains an internal obligation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)

/-- Compiling the actual hidden-material seal retains its nonce/context/plaintext and the SAME counter. -/
theorem compiled_hidden_seal_run (decode : RawDecoder) (nonce : CtxNonce) (context : CtxRecordContext)
    (plaintext : Pqxdh.Bytes) (counter : Nat) :
    (simulateQ Known.compiler (Material.sealingCall decode (.hidden nonce) context plaintext)).run counter = (do
      let reply ← AdaptiveCtxDynamicKnownKeys.Spec.query (.inl (.inl (.inr (.inr ⟨nonce, context, plaintext⟩))))
      pure (reply, counter)) := by
  simp only [Material.sealingCall, simulateQ_spec_query, Known.compiler, StateT.run]

/-- Compiling the actual known-material seal keeps its actual key/nonce and uses the SAME allocated history index. -/
theorem compiled_known_seal_run (decode : RawDecoder) (material : ratchet.RatchetMaterial)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) (counter : Nat) :
    (simulateQ Known.compiler (Material.sealingCall decode (.known material) context plaintext)).run counter = (do
      let reply ← AdaptiveCtxDynamicKnownKeys.Spec.query (.inr ⟨counter,
        RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownKey material, decode,
        .inl (.inr (.inr ⟨RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownNonce material,
          context, plaintext⟩))⟩)
      pure (reply, counter + 1)) := by
  simp only [Material.sealingCall, Known.sealCall, simulateQ_spec_query, Known.compiler, StateT.run]

/-- The actual compiled material call supplies its selected-seal syntax bound internally, without a caller resource premise. -/
theorem compiled_material_seal_bound (decode : RawDecoder) (material : Slot) (context : CtxRecordContext)
    (plaintext : Pqxdh.Bytes) (counter : Nat) :
    ((simulateQ Known.compiler (Material.sealingCall decode material context plaintext)).run counter).IsQueryBoundP
      (fun query => selectedSealQuery query = true) (match material with | .hidden _ => 1 | .known _ => 0) := by
  cases material with
  | hidden nonce =>
    rw [compiled_hidden_seal_run]
    simp [selectedSealQuery]
  | known material =>
    rw [compiled_known_seal_run]
    simp [selectedSealQuery]

/-- An actual compiled known call cannot set the selected flag, even with an arbitrary existing selected nonce journal. -/
theorem compiled_known_seal_flag (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (material : ratchet.RatchetMaterial) (context : CtxRecordContext)
    (plaintext : Pqxdh.Bytes) (counter : Nat) (before : AdaptiveCtxDynamicKnownKeys.SourceState × Bool)
    (clear : before.2 = false)
    (result : (Option CtxRomRecord × Nat) × (AdaptiveCtxDynamicKnownKeys.SourceState × Bool))
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
      ((simulateQ Known.compiler (Material.sealingCall decode (.known material) context plaintext)).run counter)).run before)) :
    result.2.2 = false :=
  nonce_single_seal_program decode crypto key _ 0
    (compiled_material_seal_bound decode (.known material) context plaintext counter) (by decide)
    before (by intro impossible; omega) clear result supported

/-- The actual compiled material call keeps the flag false from an empty selected journal, retaining its full reached source and counter. -/
theorem compiled_material_seal_flag (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) (counter : Nat)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState × Bool) (empty : before.1.selected.1.usedNonces = [])
    (clear : before.2 = false)
    (result : (Option CtxRomRecord × Nat) × (AdaptiveCtxDynamicKnownKeys.SourceState × Bool))
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
      ((simulateQ Known.compiler (Material.sealingCall decode material context plaintext)).run counter)).run before)) :
    result.2.2 = false := by
  have bound := compiled_material_seal_bound decode material context plaintext counter
  have capacity : (match material with | .hidden _ => 1 | .known _ => 0) ≤ 1 := by split <;> omega
  have single := bound.mono capacity
  exact nonce_single_seal_program decode crypto key _ 1 single (by decide) before (fun _ => empty) clear result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_hidden_seal_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_hidden_seal_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_known_seal_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_known_seal_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_material_seal_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_material_seal_bound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_known_seal_flag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_known_seal_flag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_material_seal_flag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_material_seal_flag

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_hidden_seal_run includes [simulateQ_spec_query]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_known_seal_run includes [simulateQ_spec_query]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_material_seal_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_hidden_seal_run, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_known_seal_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_known_seal_flag includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_material_seal_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_single_seal_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_material_seal_flag includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_material_seal_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_single_seal_program]
