-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentOpeningPending
import BeaconcryptCore.Computational.RawCtxNativeFramePrelude

/-! Actual initial payload admission supplies the exact protected body/tag/commitment slices. The flat CTX input keeps that payload, the prepared sequence, sender and typed AD while carrying only a Slot. The fixed private envelope does not inspect an outer raw buffer. All parser and optional branches remain original; no source-key evaluation, runtime crypto call or extra hash is introduced by this public-data adapter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)

/-- The private flat context keeps the original protected payload, sender and AD and uses its explicit prepared sequence. -/
def payloadContext (payload : Slice U8) (prepared : U64) (context : record.OpenFrameContext) :
    RawCtxWholeOwner.OpenContext :=
  ⟨[], ⟨prepared, context.sender_kid, TranscriptAuthParts.absSlice payload⟩, absBytes context.associated_data⟩

/-- Exact material-free public metadata joins the opaque material and original prepared sequence. -/
def payloadInput (material : Slot) (prepared : U64) (payload : Slice U8) (context : record.OpenFrameContext) :
    RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext :=
  ⟨material, prepared, payloadContext payload prepared context⟩

/-- The existing typed source AD discharges envelope width internally for every context. -/
theorem payload_width (material : Slot) (prepared : U64) (payload : Slice U8) (context : record.OpenFrameContext) :
    (payloadInput material prepared payload context).context.associatedData.length = 151 := by
  simp only [payloadInput, payloadContext, absBytes_length]
  rfl

/-- Material interpretation changes only the material field of the exact retained flat input. -/
theorem payload_input_map (key : CtxKey) (material : Slot) (prepared : U64)
    (payload : Slice U8) (context : record.OpenFrameContext) :
    RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key)
      (payloadInput material prepared payload context) =
      ⟨RawCtxSelectedMessageKey.interpret key material, prepared, payloadContext payload prepared context⟩ := rfl

/-- An actual admitted source splitter yields the identical complete protected-payload slices without a parser refinement premise. -/
theorem payload_parsed (payload : Slice U8) (ad : Array U8 151#usize) (sender : U64)
    (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame payload ad sender = .ok (.Some context)) :
    RawCtxFrameDecoding.fromPayload (TranscriptAuthParts.absSlice payload) =
      some (RawCtxNativeFramePrelude.contextSlices context) := by
  have exact := RawCtxNativeFramePrelude.payload_exact payload ad sender
  rw [admitted] at exact
  exact (RustM.ok.inj exact).symm

/-- The entered primitive payload call is the literal fixed-envelope Material.openingCall, including malformed and optional-failure behavior. -/
noncomputable def payloadCall (material : Slot) (prepared : U64)
    (payload : Slice U8) (context : record.OpenFrameContext) : OracleComp Known.Spec (Option Pqxdh.Bytes) :=
  Material.openingCall (payloadInput material prepared payload context)

/-- The native source key is evaluated only after mathematical material interpretation; constructor aliases remain ordinary. -/
theorem payload_key (key : CtxKey) (material : Slot) (prepared : U64)
    (payload : Slice U8) (context : record.OpenFrameContext) :
    RawCtxSourceOpen.sourceKey (RawCtxInterpretedArguments.toOpenInput
      (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key)
        (payloadInput material prepared payload context))) = materialKey material key := by
  cases material with
  | known value => rfl
  | hidden nonce => exact RawCtxSelectedMessageOpening.selected_key key nonce prepared (payloadContext payload prepared context)

/-- Actual nonce projection keeps the selected nonce or the literal known material's nonce, without resampling. -/
theorem payload_nonce (key : CtxKey) (material : Slot) (prepared : U64)
    (payload : Slice U8) (context : record.OpenFrameContext) :
    RawCtxSourceOpen.sourceNonce (RawCtxInterpretedArguments.toOpenInput
      (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key)
        (payloadInput material prepared payload context))) = materialNonce material := by
  cases material with
  | known value => rfl
  | hidden nonce => exact RawCtxSelectedMessageOpening.selected_nonce key nonce prepared (payloadContext payload prepared context)

/-- The source commitment context consists only of the exact typed AD, prepared sequence and sender. -/
def payloadRecordContext (prepared : U64) (context : record.OpenFrameContext) : CtxRecordContext :=
  ⟨⟨absBytes context.associated_data, prepared.val, context.sender_kid.val⟩,
    by simpa only [absBytes_length] using (show (151#usize).val = 151 from rfl),
    prepared.bv.isLt, context.sender_kid.bv.isLt⟩

/-- Ciphertext metadata determines the same formal-key hash address without plaintext or a cryptographic evaluator. -/
def payloadAddress (material : Slot) (prepared : U64) (context : record.OpenFrameContext) : CtxKey → CtxRO.Domain :=
  fun key => ((), outerInput (materialKey material key) (materialNonce material)
    (payloadRecordContext prepared context) (absBytes context.tag))

/-- The actual source commitment preimage is the retained public-metadata address at the same source key. -/
theorem payload_address_source (key : CtxKey) (material : Slot) (prepared : U64)
    (payload : Slice U8) (context : record.OpenFrameContext) :
    RawCtxSourceOpen.hashInput (RawCtxInterpretedArguments.toOpenInput
      (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key)
        (payloadInput material prepared payload context))) (RawCtxNativeFramePrelude.contextSlices context) =
      (payloadAddress material prepared context key).2 := by
  change outerInput (RawCtxSourceOpen.sourceKey (RawCtxInterpretedArguments.toOpenInput
      (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key)
        (payloadInput material prepared payload context))))
    (RawCtxSourceOpen.sourceNonce (RawCtxInterpretedArguments.toOpenInput
      (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key)
        (payloadInput material prepared payload context))))
    (payloadRecordContext prepared context) (absBytes context.tag) = _
  rw [payload_key, payload_nonce]
  rfl

/-- Actual source payload admission and typed AD internally supply the fixed-envelope opening source law, retaining every optional reply and full CTX poststate. -/
theorem payload_call_source (key : CtxKey) (material : Slot) (prepared : U64)
    (payload : Slice U8) (ad : Array U8 151#usize) (sender : U64) (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame payload ad sender = .ok (.Some context))
    (crypto : Pqxdh.Crypto) (next : Nat) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    let input := payloadInput material prepared payload context
    let native := RawCtxInterpretedArguments.toOpenInput
      (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key) input)
    (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (payloadCall material prepared payload context)).run (next, before) =
      (fun result => (result.1, (Material.nextAfterOpening next input,
        RawCtxSelectedMessageOpening.retain next input.material before result.2))) <$>
        RawCtxCanonicalOpening.sourceOpening crypto native
          (RawCtxCanonicalOpening.selectedTarget native (RawCtxNativeFramePrelude.contextSlices context)
            (payload_parsed payload ad sender context admitted) (payload_width material prepared payload context))
          (AdaptiveCtxSharedModes.canonicalProjection (RawCtxSelectedMessageOpening.entry next input.material before)) :=
  Component.opening_source key (payloadInput material prepared payload context) crypto next before
    (payload_width material prepared payload context) _ (payload_parsed payload ad sender context admitted)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadContext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadInput

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_width

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_input_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_input_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_parsed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_parsed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadCall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_key

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_nonce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_nonce

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadRecordContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadRecordContext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadAddress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadAddress

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_address_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_address_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_call_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_call_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_parsed includes [
  BeaconcryptCore.Computational.RawCtxNativeFramePrelude.payload_exact]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_call_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.opening_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_parsed,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_width]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_address_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_key,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_nonce]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadCall includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.openingCall]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadCall excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadAddress excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  Pqxdh.Crypto.aeadSeal,
  Pqxdh.Crypto.aeadOpen]
