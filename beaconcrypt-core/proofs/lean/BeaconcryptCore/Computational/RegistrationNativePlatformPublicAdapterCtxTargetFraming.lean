-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RawCtxUniversalDecoder
import Mathlib.Tactic.NormNum
/-! A single private reduction framing carries the actual parsed CTX target without a key or plaintext. Its metadata is the twelve-byte nonce, 151-byte associated data, and two little-endian eight-byte coordinates. This is simulator bookkeeping after the real parser, not a production network format. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterCtxTargetFraming
open CtxRomAuth CtxUnclaimedAcceptance

def littleValue (bytes : Pqxdh.Bytes) : Nat :=
  bytes.foldr (fun byte rest => byte.toNat + 256 * rest) 0

theorem littleValue_LE64 (value : Nat) (range : value < 2 ^ 64) :
    littleValue (Pqxdh.LE64 value) = value := by
  simp [littleValue, Pqxdh.LE64, List.range_succ]
  omega

def readLE64 (bytes : Pqxdh.Bytes) : Option (Fin (2 ^ 64)) :=
  if bytes.length = 8 then
    let value := littleValue bytes
    if fits : value < 2 ^ 64 then
      if Pqxdh.LE64 value = bytes then some ⟨value, fits⟩ else none
    else none
  else none

theorem readLE64_encode (value : Nat) (range : value < 2 ^ 64) :
    readLE64 (Pqxdh.LE64 value) = some ⟨value, range⟩ := by
  simp [readLE64, littleValue_LE64 value range]
  exact range

def record (bytes : Pqxdh.Bytes) : Option CtxRomRecord := do
  let parsed ← Pqxdh.decodeRecord bytes
  if tagWidth : parsed.tag.length = 16 then
    if commitWidth : parsed.commit.length = 64 then
      some ⟨parsed.body, parsed.tag, tagWidth, ⟨parsed.commit, commitWidth⟩⟩
    else none
  else none

theorem record_encode (value : CtxRomRecord) : record value.encode = some value := by
  cases value with
  | mk body tag width commit => simp [record, CtxRomRecord.toRecordCipher, width]

def encode (target : Target) : Pqxdh.Bytes :=
  target.nonce.toList ++ target.context.ad.bytes ++ Pqxdh.LE64 target.context.ad.seq ++
    Pqxdh.LE64 target.context.ad.sid ++ target.record.encode

def decode (bytes : Pqxdh.Bytes) : Option Target :=
  if nonceWidth : (bytes.take 12).length = 12 then
    if adWidth : ((bytes.drop 12).take 151).length = 151 then do
      let sequence ← readLE64 ((bytes.drop 163).take 8)
      let sender ← readLE64 ((bytes.drop 171).take 8)
      let sealedRecord ← record (bytes.drop 179)
      some ⟨⟨bytes.take 12, nonceWidth⟩,
        ⟨⟨(bytes.drop 12).take 151, sequence.val, sender.val⟩, adWidth, sequence.isLt, sender.isLt⟩,
        sealedRecord⟩
    else none
  else none

theorem decode_encode (target : Target) : decode (encode target) = some target := by
  cases target with
  | mk nonce context sealedRecord =>
    cases context with
    | mk ad width sequenceRange senderRange =>
      cases ad
      simp [decode, encode, List.drop_append, width, readLE64_encode _ sequenceRange,
        readLE64_encode _ senderRange, record_encode]

theorem encode_length (target : Target) :
    (encode target).length = target.record.encode.length + 179 := by
  simp only [encode, List.length_append, List.Vector.toList_length, target.context.bytesLength, Pqxdh.LE64_length]
  omega

theorem encode_injective : Function.Injective encode := by
  intro left right same
  have recovered := congrArg decode same
  simpa only [decode_encode, Option.some.injEq] using recovered

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterCtxTargetFraming

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterCtxTargetFraming.littleValue_LE64' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterCtxTargetFraming.littleValue_LE64

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterCtxTargetFraming.readLE64_encode' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterCtxTargetFraming.readLE64_encode

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterCtxTargetFraming.record_encode' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterCtxTargetFraming.record_encode

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode_encode' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode_encode

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterCtxTargetFraming.encode_length' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterCtxTargetFraming.encode_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterCtxTargetFraming.encode_injective' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterCtxTargetFraming.encode_injective
