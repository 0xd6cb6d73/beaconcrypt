-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotKnown
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening

/-! Actual payload and AD admission precedes every raw CTX call. Selected material uses only its nonce; known material uses a literal KnownCall whose history index is allocated internally. Parsed failed openings retain the original complete raw/cache poststate, while malformed requests reject without a component query. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)
open RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope (encode decoder)

/-- Literal source framing selects one opaque or ordinary raw opening request, without interpreting a hidden key. -/
noncomputable def openingCall (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :
    OracleComp Known.Spec (Option Pqxdh.Bytes) :=
  match RawCtxFrameDecoding.fromPayload input.context.frame.payload with
  | none => pure none
  | some _ =>
    if input.context.associatedData.length = 151 then
      match input.material with
      | .hidden nonce => Known.Spec.query (.inl (.inr (encode nonce input.sequence input.context)))
      | .known material =>
        let native : RawCtxWholeOwner.OpenInput := ⟨material, input.sequence, input.context⟩
        Known.Spec.query (.inr ⟨RawCtxSourceOpen.sourceKey native, decoder,
          .inr (encode (RawCtxSourceOpen.sourceNonce native) input.sequence input.context)⟩)
    else pure none

/-- Only an admitted known constructor consumes the compiler's next history index, regardless of its optional reply. -/
noncomputable def nextAfterOpening (next : Nat)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) : Nat :=
  match RawCtxFrameDecoding.fromPayload input.context.frame.payload with
  | none => next
  | some _ =>
    if input.context.associatedData.length = 151 then
      match input.material with
      | .hidden _ => next
      | .known _ => next + 1
    else next

/-- Internal history allocation forwards the complete actual frozen raw source call for every admitted or malformed input. -/
theorem opening_forward (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (next : Nat) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Known.source real decode crypto key) (openingCall input)).run (next, before) =
      (fun result => (result.1, (nextAfterOpening next input, result.2))) <$>
        (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl real decode crypto key)
          (RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call next input)).run before := by
  cases parsed : RawCtxFrameDecoding.fromPayload input.context.frame.payload with
  | none =>
      simp only [openingCall, nextAfterOpening,
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call, parsed,
        simulateQ_pure, StateT.run_pure, map_pure]
  | some slices =>
      by_cases width : input.context.associatedData.length = 151
      · cases material : input.material with
        | hidden nonce =>
            simp only [openingCall, nextAfterOpening,
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call, parsed, width, ite_true,
              material, simulateQ_spec_query]
            exact Known.selected_run real decode crypto key _ next before
        | known material =>
            simp only [openingCall, nextAfterOpening,
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call, parsed, width, ite_true,
              material, simulateQ_spec_query]
            exact Known.known_run real decode crypto key _ next before
      · simp only [openingCall, nextAfterOpening,
          RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call, parsed, width, ite_false,
          simulateQ_pure, StateT.run_pure, map_pure]

/-- Every admitted actual raw call retains its optional result and complete canonical/source histories and authoritative cache. -/
theorem opening_source (key : CtxKey)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (crypto : Pqxdh.Crypto) (next : Nat) (before : AdaptiveCtxDynamicKnownKeys.SourceState)
    (width : input.context.associatedData.length = 151) (slices : RawCtxFrameDecoding.Slices)
    (parsed : RawCtxFrameDecoding.fromPayload input.context.frame.payload = some slices) :
    (simulateQ (Known.source true decoder crypto key) (openingCall input)).run (next, before) =
      (fun result => (result.1, (nextAfterOpening next input,
        RawCtxSelectedMessageOpening.retain next input.material before result.2))) <$>
        RawCtxCanonicalOpening.sourceOpening crypto (RawCtxInterpretedArguments.toOpenInput
          (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key) input))
          (RawCtxCanonicalOpening.selectedTarget (RawCtxInterpretedArguments.toOpenInput
            (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key) input)) slices parsed width)
          (AdaptiveCtxSharedModes.canonicalProjection (RawCtxSelectedMessageOpening.entry next input.material before)) := by
  rw [opening_forward,
    RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_source next key input crypto before width slices parsed]
  simp only [Functor.map_map]

/-- Malformed payload or AD rejects before a component call and therefore consumes no known history entry. -/
theorem opening_rejected (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (rejected : RawCtxFrameDecoding.fromPayload input.context.frame.payload = none ∨ input.context.associatedData.length ≠ 151) :
    openingCall input = pure none ∧ ∀ next, nextAfterOpening next input = next := by
  rcases rejected with malformed | width
  · constructor
    · simp only [openingCall, malformed]
    · intro next
      simp only [nextAfterOpening, malformed]
  · simp only [openingCall, nextAfterOpening, width, ite_false]
    cases RawCtxFrameDecoding.fromPayload input.context.frame.payload <;> exact ⟨rfl, fun _ => rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.openingCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.openingCall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.nextAfterOpening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.nextAfterOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.opening_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.opening_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.opening_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.opening_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.opening_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.opening_rejected

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.opening_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.opening_forward,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.openingCall excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys.sourceImpl,
  BeaconcryptCore.Computational.CtxRomAuth.ctxRandomOracle]
