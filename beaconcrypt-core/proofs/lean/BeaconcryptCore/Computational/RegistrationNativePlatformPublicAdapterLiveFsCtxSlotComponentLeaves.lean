-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponent
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotAmbient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSealing
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotOpening

/-! Concrete component-mode ambient draws, public hashing, literal known seals and actual material opening retain their complete replies, indices, histories and shared cache. Selected sealing uses the unconditional authorized functional component. No selected freshness, runtime source evaluator, byte inequality or caller whole-method certificate is introduced. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)

/-- A literal original coin draw keeps every CTX and allocation coordinate unchanged in component mode. -/
theorem coin_query_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : unifSpec.Domain) (before : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (source decode crypto key) (Known.coin query)).run before =
      (fun value => (value, before)) <$> (unifSpec.query query : ProbComp _) := by
  rw [Known.coin, simulateQ_spec_query, nonseal_eq decode crypto key _ (by intro input; simp)]
  simpa only [Known.coin, simulateQ_spec_query] using Known.coin_query_source true decode crypto key query before

/-- The exact adaptive ambient program keeps its genuine probability work and full unchanged CTX source state. -/
theorem coin_program_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    {A : Type} (work : ProbComp A) (before : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (source decode crypto key) (simulateQ Known.coin work)).run before =
      (fun value => (value, before)) <$> work := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query continuation ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, coin_query_source,
        bind_map_left, map_bind, ih]

/-- A public hash retains the actual digest/cache and complete public-input journal under the unchanged component branch. -/
theorem hash_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (bytes : Pqxdh.Bytes) (before : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (source decode crypto key) (Known.hash bytes)).run before =
      (fun result => (result.1, (before.1, Known.afterHash bytes before.2 result.2))) <$>
        (ctxRandomOracle ((), bytes)).run before.2.cache := by
  rw [Known.hash, simulateQ_spec_query, nonseal_eq decode crypto key _ (by intro input; simp)]
  simpa only [Known.hash, simulateQ_spec_query] using Known.hash_source true decode crypto key bytes before

/-- Every actual component hash preserves old answers and stores its exact returned digest, including aliased addresses. -/
theorem hash_cached (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (bytes : Pqxdh.Bytes) (before : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : CtxDigest × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (source decode crypto key) (Known.hash bytes)).run before)) :
    before.2.cache ≤ result.2.2.cache ∧ result.2.2.cache ((), bytes) = some result.1 := by
  rw [hash_source, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  exact MldsaSharedAuthentication.query_cached bytes before.2.cache raw reached

/-- A known seal stays a literal ordinary KnownCall, using only its internally pristine OTHER entry and retaining the full source poststate. -/
theorem known_seal_source (targetDecode : RawDecoder) (crypto : Pqxdh.Crypto) (targetKey : CtxKey)
    (key : CtxKey) (decode : RawDecoder) (input : CtxSealInput) (next : Nat)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) (untouched : Known.Untouched (next, before)) :
    (simulateQ (source targetDecode crypto targetKey) (Known.sealCall key decode input)).run (next, before) =
      (do
        let result ← (simulateQ ctxRandomOracle (ctxSeal crypto key input)).run before.cache
        pure (some result.1, (next + 1, Known.afterSeal before next input result.1 result.2))) := by
  rw [Known.sealCall, simulateQ_spec_query, nonseal_eq targetDecode crypto targetKey _ (by intro value; simp)]
  simpa only [Known.sealCall, simulateQ_spec_query] using
    Known.seal_source true targetDecode crypto targetKey key decode input next before untouched

/-- Every hidden material seal executes the actual functional source seal and complete journal without a selected nonce admission premise. -/
theorem hidden_seal_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (nonce : CtxNonce) (context : CtxRecordContext) (plaintext : List UInt8)
    (next : Nat) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (source decode crypto key) (Material.sealingCall decode (.hidden nonce) context plaintext)).run
      (next, before) =
      (do
        let result ← (simulateQ ctxRandomOracle (ctxSeal crypto key ⟨nonce, context, plaintext⟩)).run before.cache
        pure (some result.1, (next,
          RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before
            ⟨nonce, context, plaintext⟩ result.1 result.2))) := by
  rw [Material.sealingCall, simulateQ_spec_query, selected_seal_run]
  rw [bind_pure_comp]

/-- The actual all-input material opening is entirely in unchanged raw/Known branches, with no skipped malformed or optional-failure case. -/
theorem opening_eq (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :
    simulateQ (source decode crypto key) (Material.openingCall input) =
      simulateQ (Known.source true decode crypto key) (Material.openingCall input) := by
  cases parsed : RawCtxFrameDecoding.fromPayload input.context.frame.payload with
  | none => simp only [Material.openingCall, parsed, simulateQ_pure]
  | some slices =>
      by_cases width : input.context.associatedData.length = 151
      · cases material : input.material with
        | hidden nonce =>
            simp only [Material.openingCall, parsed, width, ite_true, material, simulateQ_spec_query]
            exact nonseal_eq decode crypto key _ (by intro value; simp)
        | known value =>
            simp only [Material.openingCall, parsed, width, ite_true, material, simulateQ_spec_query]
            exact nonseal_eq decode crypto key _ (by intro value; simp)
      · simp only [Material.openingCall, parsed, width, ite_false, simulateQ_pure]

/-- The complete literal raw-opening forwarding keeps all admission branches, actual optional reply and internally allocated index in component mode. -/
theorem opening_forward (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (next : Nat) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (source decode crypto key) (Material.openingCall input)).run (next, before) =
      (fun result => (result.1, (Material.nextAfterOpening next input, result.2))) <$>
        (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decode crypto key)
          (RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call next input)).run before := by
  rw [opening_eq]
  exact Material.opening_forward true decode crypto key input next before

/-- An admitted opening at the fixed envelope decoder retains the literal optional result and complete source/cache state; actual controllers supply parsing and width internally. -/
theorem opening_source (key : CtxKey)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (crypto : Pqxdh.Crypto) (next : Nat) (before : AdaptiveCtxDynamicKnownKeys.SourceState)
    (width : input.context.associatedData.length = 151) (slices : RawCtxFrameDecoding.Slices)
    (parsed : RawCtxFrameDecoding.fromPayload input.context.frame.payload = some slices) :
    (simulateQ (source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (Material.openingCall input)).run (next, before) =
      (fun result => (result.1, (Material.nextAfterOpening next input,
        RawCtxSelectedMessageOpening.retain next input.material before result.2))) <$>
        RawCtxCanonicalOpening.sourceOpening crypto (RawCtxInterpretedArguments.toOpenInput
          (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key) input))
          (RawCtxCanonicalOpening.selectedTarget (RawCtxInterpretedArguments.toOpenInput
            (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key) input)) slices parsed width)
          (AdaptiveCtxSharedModes.canonicalProjection (RawCtxSelectedMessageOpening.entry next input.material before)) := by
  rw [opening_eq]
  exact Material.opening_source key input crypto next before width slices parsed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.coin_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.coin_query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.coin_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.coin_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_cached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.known_seal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.known_seal_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hidden_seal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hidden_seal_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.opening_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.opening_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.opening_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.opening_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.opening_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.opening_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.coin_program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.coin_query_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_cached includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_source,
  BeaconcryptCore.Computational.MldsaSharedAuthentication.query_cached]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.known_seal_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.nonseal_eq,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.seal_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hidden_seal_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.selected_seal_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hidden_seal_source excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_fresh,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_repeat]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.opening_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.opening_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder]
