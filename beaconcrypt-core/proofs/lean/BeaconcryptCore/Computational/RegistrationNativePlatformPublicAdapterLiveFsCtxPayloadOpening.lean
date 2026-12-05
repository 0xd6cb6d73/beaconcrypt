-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope
/-! One fixed private-payload decoder covers ordinary and registration primitive openings without a raw-buffer or frame-reader premise. The actual prepared sequence, sender, AD, protected bytes and malformed-input rejection are preserved. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf RawCtxSelectedMessageKey
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxSharedModes
open RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope (encode decoder)
open RawCtxSelectedMessageOpening (nativeInput entry retain)

/-- Framing checks precede the selected or known-key component request. -/
noncomputable def call (slot : Nat)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :
    OracleComp AdaptiveCtxDynamicKnownKeys.Spec (Option Pqxdh.Bytes) :=
  match RawCtxFrameDecoding.fromPayload input.context.frame.payload with
  | none => pure none
  | some _ =>
    if input.context.associatedData.length = 151 then
      match input.material with
      | .hidden nonce => AdaptiveCtxDynamicKnownKeys.Spec.query (.inl (.inr (encode nonce input.sequence input.context)))
      | .known material =>
        let native : RawCtxWholeOwner.OpenInput := ⟨material, input.sequence, input.context⟩
        AdaptiveCtxDynamicKnownKeys.Spec.query (.inr ⟨slot, RawCtxSourceOpen.sourceKey native, decoder,
          .inr (encode (RawCtxSourceOpen.sourceNonce native) input.sequence input.context)⟩)
    else pure none

/-- One fixed payload decoder realizes every actual parsed primitive target and full shared cache, including synthetic registration contexts. -/
theorem target_open (input : RawCtxWholeOwner.OpenInput) (crypto : Pqxdh.Crypto) (state : AdaptiveCtxSharedModes.State)
    (width : input.context.associatedData.length = 151) (slices : RawCtxFrameDecoding.Slices)
    (parsed : RawCtxFrameDecoding.fromPayload input.context.frame.payload = some slices) :
    (targetImpl true decoder crypto (RawCtxSourceOpen.sourceKey input)
      (.inr (encode (RawCtxSourceOpen.sourceNonce input) input.sequence input.context))).run state =
      (fun result => (result.1, RawCtxSharedSourceOpening.retain state result.2)) <$>
        RawCtxCanonicalOpening.sourceOpening crypto input
          (RawCtxCanonicalOpening.selectedTarget input slices parsed width) (canonicalProjection state) := by
  rw [RawCtxSharedSourceOpening.real_complete]
  have accepted := RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.native_target input width slices parsed
  have native := RawCtxCanonicalOpening.sourceOpening_canonical crypto input slices parsed width
    (fun _ => some (RawCtxCanonicalOpening.selectedTarget input slices parsed width)) (canonicalProjection state) rfl
  rw [native]
  simp only [AdaptiveCtxCanonical.canonicalImpl, StateT.run, AdaptiveCtxCanonical.canonicalRaw, accepted]
  rfl

/-- Selected material needs only its actual nonce/context; the unavailable key stays in the private interpreter. -/
theorem selected_call (slot : Nat) (key : RootOutput) (nonce : NonceOutput) (sequence : Std.U64)
    (context : RawCtxWholeOwner.OpenContext) (crypto : Pqxdh.Crypto) (state : AdaptiveCtxDynamicKnownKeys.SourceState)
    (width : context.associatedData.length = 151) (slices : RawCtxFrameDecoding.Slices)
    (parsed : RawCtxFrameDecoding.fromPayload context.frame.payload = some slices) :
    (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder crypto key)
      (call slot ⟨.hidden nonce, sequence, context⟩)).run state =
      (fun result => (result.1, retain slot (.hidden nonce) state result.2)) <$>
        RawCtxCanonicalOpening.sourceOpening crypto (nativeInput key nonce sequence context)
          (RawCtxCanonicalOpening.selectedTarget (nativeInput key nonce sequence context) slices parsed width)
          (canonicalProjection (entry slot (.hidden nonce) state)) := by
  simp only [call, parsed, width, ite_true, simulateQ_spec_query]
  change (do
    let result ← (simulateQ AdaptiveCtxSharedHash.hashImpl
      ((localImpl true decoder crypto key (.inr (encode nonce sequence context))).run state.selected)).run state.cache
    pure (result.1.1, {state with selected := result.1.2, cache := result.2})) = _
  have actual := target_open (nativeInput key nonce sequence context) crypto (state.selected, state.cache) width slices parsed
  rw [RawCtxSelectedMessageOpening.selected_key, RawCtxSelectedMessageOpening.selected_nonce] at actual
  simp only [nativeInput] at actual ⊢
  rw [AdaptiveCtxSharedModes.local_from_target, actual]
  simp only [bind_pure_comp, Functor.map_map, AdaptiveCtxSharedModes.dismantle]
  rfl

/-- Known material keeps its genuine local key with the same payload decoder, including selected-key aliases. -/
theorem known_call (slot : Nat) (key : RootOutput) (material : RatchetMaterial) (sequence : Std.U64)
    (context : RawCtxWholeOwner.OpenContext) (crypto : Pqxdh.Crypto) (state : AdaptiveCtxDynamicKnownKeys.SourceState)
    (width : context.associatedData.length = 151) (slices : RawCtxFrameDecoding.Slices)
    (parsed : RawCtxFrameDecoding.fromPayload context.frame.payload = some slices) :
    (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder crypto key)
      (call slot ⟨.known material, sequence, context⟩)).run state =
      (fun result => (result.1, retain slot (.known material) state result.2)) <$>
        RawCtxCanonicalOpening.sourceOpening crypto ⟨material, sequence, context⟩
          (RawCtxCanonicalOpening.selectedTarget ⟨material, sequence, context⟩ slices parsed width)
          (canonicalProjection (entry slot (.known material) state)) := by
  simp only [call, parsed, width, ite_true, simulateQ_spec_query]
  change (do
    let result ← (simulateQ AdaptiveCtxSharedHash.hashImpl
      ((localImpl true decoder crypto (RawCtxSourceOpen.sourceKey ⟨material, sequence, context⟩)
        (.inr (encode (RawCtxSourceOpen.sourceNonce ⟨material, sequence, context⟩) sequence context))).run
          (state.others slot))).run state.cache
    pure (result.1.1, {state with others := Function.update state.others slot result.1.2, cache := result.2})) = _
  rw [AdaptiveCtxSharedModes.local_from_target, target_open ⟨material, sequence, context⟩ crypto
    (state.others slot, state.cache) width slices parsed]
  simp only [bind_pure_comp, Functor.map_map, AdaptiveCtxSharedModes.dismantle]
  rfl

/-- Parsed source calls preserve every optional failure and shared-cache field without a raw-buffer, pin or frame-reader premise. -/
theorem call_source (slot : Nat) (key : RootOutput)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (crypto : Pqxdh.Crypto) (state : AdaptiveCtxDynamicKnownKeys.SourceState)
    (width : input.context.associatedData.length = 151) (slices : RawCtxFrameDecoding.Slices)
    (parsed : RawCtxFrameDecoding.fromPayload input.context.frame.payload = some slices) :
    (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder crypto key) (call slot input)).run state =
      (fun result => (result.1, retain slot input.material state result.2)) <$>
        RawCtxCanonicalOpening.sourceOpening crypto (RawCtxInterpretedArguments.toOpenInput
          (RawCtxInterpretedArguments.mapInput (interpret key) input))
          (RawCtxCanonicalOpening.selectedTarget (RawCtxInterpretedArguments.toOpenInput
            (RawCtxInterpretedArguments.mapInput (interpret key) input)) slices parsed width)
          (canonicalProjection (entry slot input.material state)) := by
  rcases input with ⟨material, sequence, context⟩
  cases material with
  | hidden nonce => exact selected_call slot key nonce sequence context crypto state width slices parsed
  | known material => exact known_call slot key material sequence context crypto state width slices parsed

/-- Malformed payload or AD rejects locally in both the opaque program and native source primitive, with no cryptographic query. -/
theorem rejected_source (slot : Nat) (key : RootOutput)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) (crypto : Pqxdh.Crypto)
    (rejected : RawCtxFrameDecoding.fromPayload input.context.frame.payload = none ∨ input.context.associatedData.length ≠ 151) :
    call slot input = pure none ∧
      simulateQ (RawCtxSourceOpen.romAdapter crypto) (RawCtxSourceOpen.openInput
        (RawCtxInterpretedArguments.toOpenInput (RawCtxInterpretedArguments.mapInput (interpret key) input))) = pure none := by
  rcases rejected with malformed | width
  · simp only [call, malformed, RawCtxSourceOpen.openInput, RawCtxInterpretedArguments.toOpenInput,
      RawCtxInterpretedArguments.mapInput, simulateQ_pure, and_self]
  · constructor
    · simp only [call, width, ite_false]
      cases RawCtxFrameDecoding.fromPayload input.context.frame.payload <;> rfl
    · simp only [RawCtxSourceOpen.openInput, RawCtxInterpretedArguments.toOpenInput,
        RawCtxInterpretedArguments.mapInput, width, ite_false]
      cases RawCtxFrameDecoding.fromPayload input.context.frame.payload <;> rfl

#guard_full_output_values call_source includes [target_open, RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.native_target]
#guard_full_output_values rejected_source includes [RawCtxSourceOpen.openInput]
#guard_full_output_values call excludes [RawCtxSelectedMessageKey.interpret]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.target_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.target_open

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.selected_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.selected_call

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.known_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.known_call

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.rejected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.rejected_source
