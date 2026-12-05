-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadWord
/-! One private payload envelope supports ordinary and registration CTX primitive openings using their actual nonce, AD, prepared sequence, decoded sender and protected payload. It needs no retained raw network buffer. The fixed key-free decoder rejects malformed framing and payloads; outer source authentication/admission remains separate unchanged computation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadWord (word word_decode)

/-- Private query-domain and codec-version prefix, unrelated to production wire framing. -/
def domain : Pqxdh.Bytes := [0xBC, 0x46, 0x53, 1]

def encode (nonce : CtxNonce) (sequence : Std.U64) (context : RawCtxWholeOwner.OpenContext) : Pqxdh.Bytes :=
  domain ++ nonce.toList ++ context.associatedData ++ (word sequence).toList ++
    (word context.frame.sender).toList ++ context.frame.payload

/-- Metadata normalizes into the same typed CTX target without using a plaintext or secret key. -/
noncomputable def decoder : RawDecoder := fun encoded =>
  if encoded.take 4 = domain then
    if nonceWidth : ((encoded.drop 4).take 12).length = 12 then
      let nonce : CtxNonce := ⟨(encoded.drop 4).take 12, nonceWidth⟩
      let ad := (encoded.drop 16).take 151
      if adWidth : ad.length = 151 then
        let sequence := Nat.ofDigits 256 (((encoded.drop 167).take 8).map UInt8.toNat)
        let sender := Nat.ofDigits 256 (((encoded.drop 175).take 8).map UInt8.toNat)
        if sequenceRange : sequence < 2 ^ 64 then
          if senderRange : sender < 2 ^ 64 then
            let payload := encoded.drop 183
            match parsed : RawCtxFrameDecoding.fromPayload payload with
            | none => none
            | some slices => some ⟨nonce, ⟨⟨ad, sequence, sender⟩, adWidth, sequenceRange, senderRange⟩,
                RawCtxKeyFreeDecoder.record ⟨0#u64, 0#u64, payload⟩ slices parsed⟩
          else none
        else none
      else none
    else none
  else none

/-- Every private field is recovered at its fixed-width position from the actual source arguments. -/
theorem fields (nonce : CtxNonce) (sequence : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (width : context.associatedData.length = 151) :
    (encode nonce sequence context).take 4 = domain ∧
      ((encode nonce sequence context).drop 4).take 12 = nonce.toList ∧
      ((encode nonce sequence context).drop 16).take 151 = context.associatedData ∧
      ((encode nonce sequence context).drop 167).take 8 = (word sequence).toList ∧
      ((encode nonce sequence context).drop 175).take 8 = (word context.frame.sender).toList ∧
      (encode nonce sequence context).drop 183 = context.frame.payload := by
  simp [encode, domain, width, List.drop_append]

/-- The same fixed decoder gives the exact reached primitive target for ordinary and synthetic registration frames. -/
theorem decoder_encode (nonce : CtxNonce) (sequence : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (width : context.associatedData.length = 151) (slices : RawCtxFrameDecoding.Slices)
    (parsed : RawCtxFrameDecoding.fromPayload context.frame.payload = some slices) :
    decoder (encode nonce sequence context) =
      some (RawCtxKeyFreeDecoder.target nonce sequence context.frame context.associatedData slices parsed width) := by
  obtain ⟨headEq, noncePart, adPart, sequencePart, senderPart, payloadPart⟩ := fields nonce sequence context width
  have sequenceRange : (sequence : Nat) < 2 ^ 64 := sequence.bv.isLt
  have senderRange : (context.frame.sender : Nat) < 2 ^ 64 := context.frame.sender.bv.isLt
  simp only [decoder, headEq, ite_true, noncePart, List.Vector.toList_length, _root_.dite_true,
    adPart, width, sequencePart, senderPart, word_decode, sequenceRange, senderRange]
  rw [payloadPart]
  change (match selected : RawCtxFrameDecoding.fromPayload context.frame.payload with
    | none => none
    | some found => some (⟨nonce, ⟨⟨context.associatedData, sequence.val, context.frame.sender.val⟩,
        width, sequence.bv.isLt, context.frame.sender.bv.isLt⟩,
        RawCtxKeyFreeDecoder.record ⟨0#u64, 0#u64, context.frame.payload⟩ found selected⟩ : CtxUnclaimedAcceptance.Target)) = _
  split
  · rename_i absent
    cases parsed.symm.trans absent
  · rename_i actual actualParsed
    have identical := Option.some.inj (actualParsed.symm.trans parsed)
    cases identical
    rfl

/-- Every actual source material has the same private target after its nonce is extracted locally by the world interpreter. -/
theorem native_target (input : RawCtxWholeOwner.OpenInput) (width : input.context.associatedData.length = 151)
    (slices : RawCtxFrameDecoding.Slices) (parsed : RawCtxFrameDecoding.fromPayload input.context.frame.payload = some slices) :
    decoder (encode (RawCtxSourceOpen.sourceNonce input) input.sequence input.context) =
      some (RawCtxCanonicalOpening.selectedTarget input slices parsed width) := by
  rw [RawCtxKeyFreeDecoder.target_source]
  exact decoder_encode (RawCtxSourceOpen.sourceNonce input) input.sequence input.context width slices parsed

/-- The material-free decoder reconstructs the original selected source target without a raw-buffer, pin or frame-reader premise. -/
theorem selected_target (key : RootOutput) (nonce : NonceOutput) (sequence : Std.U64)
    (context : RawCtxWholeOwner.OpenContext) (width : context.associatedData.length = 151)
    (slices : RawCtxFrameDecoding.Slices) (parsed : RawCtxFrameDecoding.fromPayload context.frame.payload = some slices) :
    decoder (encode nonce sequence context) = some (RawCtxCanonicalOpening.selectedTarget
      (RawCtxSelectedMessageOpening.nativeInput key nonce sequence context) slices parsed width) := by
  rw [RawCtxKeyFreeDecoder.target_source, RawCtxSelectedMessageOpening.selected_nonce]
  exact decoder_encode nonce sequence context width slices parsed

#guard_full_output_values selected_target includes [decoder_encode, fields, word_decode]
#guard_full_output_values decoder excludes [RawCtxSelectedMessageKey.interpret, RawCtxSourceOpen.sourceKey]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.domain' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.domain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.encode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.encode

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder_encode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder_encode

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.native_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.native_target

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.selected_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.selected_target

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.encode excludes [BeaconcryptCore.Computational.RawCtxWholeOwner.OpenContext.raw]
