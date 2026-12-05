-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotKnownSeal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing

/-! Every typed material seal is a literal selected or known CTX request. The known constructor stays known even when its bytes alias the selected key. The initialized compiler allocates known history internally; selected nonce refusal stays an explicit component stop for the existing nonce-stopped consumer. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)

/-- Material constructor alone chooses the literal selected or newly indexed known CTX request. -/
def sealingCall (decode : RawDecoder) (material : Slot) (context : CtxRecordContext) (plaintext : List UInt8) :
    OracleComp Known.Spec (Option CtxRomRecord) :=
  match material with
  | .hidden nonce => Known.Spec.query (.inl (.inl (.inr (.inr ⟨nonce, context, plaintext⟩))))
  | .known value => Known.sealCall
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownKey value) decode
      ⟨RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownNonce value, context, plaintext⟩

/-- The original initial-record capability supplies its literal public context and actual plaintext. -/
def initialSeal {K : Type} (decode : RawDecoder)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K) (plaintext : Slice U8) :
    OracleComp Known.Spec (Option CtxRomRecord) :=
  sealingCall decode value.material (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
    (TranscriptAuthParts.absSlice plaintext)

/-- A known constructor uses the actual typed seal and complete shared source state at its internally unused entry. -/
theorem known_source (real : Bool) (targetDecode : RawDecoder) (crypto : Pqxdh.Crypto) (targetKey : CtxKey)
    (decode : RawDecoder) (material : ratchet.RatchetMaterial) (context : CtxRecordContext) (plaintext : List UInt8)
    (next : Nat) (before : AdaptiveCtxDynamicKnownKeys.SourceState) (untouched : Known.Untouched (next, before)) :
    (simulateQ (Known.source real targetDecode crypto targetKey) (sealingCall decode (.known material) context plaintext)).run
      (next, before) =
      (do
        let result ← (simulateQ ctxRandomOracle (ctxSeal crypto
          (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownKey material)
          ⟨RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownNonce material, context, plaintext⟩)).run before.cache
        pure (some result.1, (next + 1, Known.afterSeal before next
          ⟨RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownNonce material, context, plaintext⟩
          result.1 result.2))) :=
  Known.seal_source real targetDecode crypto targetKey _ decode _ next before untouched

/-- A fresh selected nonce preserves the original selected CTX reply and every source history/cache field. -/
theorem hidden_fresh (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (nonce : CtxNonce) (context : CtxRecordContext) (plaintext : List UInt8)
    (next : Nat) (before : AdaptiveCtxDynamicKnownKeys.SourceState) (fresh : nonce ∉ before.selected.1.usedNonces) :
    (simulateQ (Known.source true decode crypto key) (sealingCall decode (.hidden nonce) context plaintext)).run
      (next, before) =
      (do
        let result ← (simulateQ ctxRandomOracle (ctxSeal crypto key ⟨nonce, context, plaintext⟩)).run before.cache
        pure (some result.1, (next,
          RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before
            ⟨nonce, context, plaintext⟩ result.1 result.2))) := by
  have selected := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_fresh
    decode crypto key ⟨nonce, context, plaintext⟩ before fresh
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall, simulateQ_spec_query] at selected
  rw [sealingCall, simulateQ_spec_query, Known.selected_run, selected]
  simp only [map_bind, map_pure]

/-- A repeated selected nonce retains the original explicit nonce stop and complete unchanged component state. -/
theorem hidden_repeat (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (nonce : CtxNonce) (context : CtxRecordContext) (plaintext : List UInt8)
    (next : Nat) (before : AdaptiveCtxDynamicKnownKeys.SourceState) (used : nonce ∈ before.selected.1.usedNonces) :
    (simulateQ (Known.source true decode crypto key) (sealingCall decode (.hidden nonce) context plaintext)).run
      (next, before) = pure (none, (next, before)) := by
  have selected := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_repeat
    decode crypto key ⟨nonce, context, plaintext⟩ before used
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall, simulateQ_spec_query] at selected
  rw [sealingCall, simulateQ_spec_query, Known.selected_run, selected]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.sealingCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.sealingCall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.initialSeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.initialSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.known_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.known_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.hidden_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.hidden_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.hidden_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.hidden_repeat

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.known_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.seal_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.initialSeal excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.keyAt]
