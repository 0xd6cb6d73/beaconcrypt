-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordOpenNative

/-! Ordinary opening accounting depends on the actual incoming ciphertext metadata and the digest retained by its SAME hash. The source-only gate cannot be inferred from an optional AEAD reply. Public input views retain prepared sequence/sender/AD and constructor aliases without plaintext or a runtime key evaluator. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)

/-- This typed opening context preserves the actual public AD, prepared sequence and decoded sender; raw wire bytes, material and plaintext do not enter the record context. -/
def rawOpenContext (sequence : U64) (context : RawCtxWholeOwner.OpenContext)
    (admitted : context.associatedData.length = 151) : CtxRecordContext :=
  ⟨⟨context.associatedData, sequence.val, context.frame.sender.val⟩,
    admitted, sequence.bv.isLt, context.frame.sender.bv.isLt⟩

/-- The address uses only Slot material and the actual public tag/context; its formal source-key argument is evaluated solely by source projection. -/
def rawOpenAddress (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (slices : RawCtxFrameDecoding.Slices) (admitted : input.context.associatedData.length = 151) :
    CtxKey → CtxRO.Domain := fun key =>
  ((), outerInput (materialKey input.material key) (materialNonce input.material)
    (rawOpenContext input.sequence input.context admitted) slices.tag)

/-- Actual constructor mapping recovers the same native key/nonce and public opening context, without classifying equal key bytes or adding a caller source/context equation. -/
theorem raw_open_input_source (key : CtxKey)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (admitted : input.context.associatedData.length = 151) :
    let native : RawCtxWholeOwner.OpenInput :=
      ⟨RawCtxSelectedMessageKey.interpret key input.material, input.sequence, input.context⟩
    RawCtxSourceOpen.sourceKey native = materialKey input.material key ∧
      RawCtxSourceOpen.sourceNonce native = materialNonce input.material ∧
      RawCtxSourceOpen.sourceContext native admitted = rawOpenContext input.sequence input.context admitted := by
  rcases input with ⟨material, sequence, context⟩
  cases material with
  | known value => exact ⟨rfl, rfl, rfl⟩
  | hidden nonce => exact ⟨RawCtxSelectedMessageOpening.selected_key key nonce sequence context,
      RawCtxSelectedMessageOpening.selected_nonce key nonce sequence context, rfl⟩

/-- The original commitment hash bytes are precisely the retained actual public-metadata address at the SAME source key, for every known alias and hidden nonce. -/
theorem raw_open_address_source (key : CtxKey)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (slices : RawCtxFrameDecoding.Slices) (admitted : input.context.associatedData.length = 151) :
    RawCtxSourceOpen.hashInput
      ⟨RawCtxSelectedMessageKey.interpret key input.material, input.sequence, input.context⟩ slices =
        (rawOpenAddress input slices admitted key).2 := by
  change outerInput
    (RawCtxSourceOpen.sourceKey ⟨RawCtxSelectedMessageKey.interpret key input.material, input.sequence, input.context⟩)
    (RawCtxSourceOpen.sourceNonce ⟨RawCtxSelectedMessageKey.interpret key input.material, input.sequence, input.context⟩)
    (rawOpenContext input.sequence input.context admitted) slices.tag = _
  rw [(raw_open_input_source key input admitted).1, (raw_open_input_source key input admitted).2.1]
  rfl

/-- The passive entered-opening bit reads only the already retained digest, independently of whether AEAD ultimately returns None. -/
def openingEntered (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (slices : RawCtxFrameDecoding.Slices) (admitted : input.context.associatedData.length = 151) :
    SourceValue Bool := fun key cache =>
  match cache (rawOpenAddress input slices admitted key) with
  | none => false
  | some digest => decide (digest.toList = slices.commitment)

/-- At the actual reached hash answer, the stored metadata is exactly the original commitment equality test; no caller bit or successful AEAD premise is needed. -/
theorem opening_entered_cached (key : CtxKey)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (slices : RawCtxFrameDecoding.Slices) (admitted : input.context.associatedData.length = 151)
    (cache : CtxRO.QueryCache) (digest : CtxDigest)
    (cached : cache (rawOpenAddress input slices admitted key) = some digest) :
    openingEntered input slices admitted key cache = decide (digest.toList = slices.commitment) := by
  simp only [openingEntered, cached]

/-- The gate is local at the actual grown cut because its sole queried address is the one retained by that SAME hash, even for aliases and repeated requests. -/
theorem opening_entered_local (key : CtxKey) (cut : Cache.Cut)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (slices : RawCtxFrameDecoding.Slices) (admitted : input.context.associatedData.length = 151) :
    Cache.SourceLocal key (Cache.touch cut (rawOpenAddress input slices admitted))
      (openingEntered input slices admitted) := by
  have retained : Cache.touch cut (rawOpenAddress input slices admitted) key
      (rawOpenAddress input slices admitted key) = true := by
    simp only [Cache.touch, decide_true, Bool.true_or]
  intro cache
  simp only [openingEntered, Cache.restrict, QueryCache.ofFn, retained, ite_true]

private def rawHashCounts {n : Nat} (before : RecordState n)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (slices : RawCtxFrameDecoding.Slices) (admitted : input.context.associatedData.length = 151) :
    SourceValue PqxdhRecordLiftWorld.Counts := fun key cache =>
  let oldCache := Cache.restrict key before.primitive.2 cache
  let counts := before.primitive.1 key oldCache
  {counts with
    uniform := counts.uniform + Known.hashBill (rawOpenAddress input slices admitted key).2 oldCache
    native := Function.update counts.native RawCtxMixedOwner.CallKind.hash (counts.native .hash + 1)}

/-- Complete ordinary opening metadata retains the old-cut hash bill/native.hash charge and the SAME digest-gated native.opening charge, preserving every other World field. -/
def afterRawOpening {n : Nat} (before : RecordState n)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (slices : RawCtxFrameDecoding.Slices) (admitted : input.context.associatedData.length = 151) : RecordState n :=
  {before with primitive := ((fun key cache =>
    let hashed := rawHashCounts before input slices admitted key cache
    if openingEntered input slices admitted key cache then
      {hashed with native := Function.update hashed.native RawCtxMixedOwner.CallKind.opening (hashed.native .opening + 1)}
    else hashed), Cache.touch before.primitive.2 (rawOpenAddress input slices admitted))}

/-- Both hash accounting and the conditional opening charge depend only on the actual grown current cut; no old counter or unrelated cache coordinate is erased. -/
theorem after_raw_open_local {n : Nat} (key : CtxKey) (before : RecordState n)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (slices : RawCtxFrameDecoding.Slices) (admitted : input.context.associatedData.length = 151) :
    RecordLocal key (afterRawOpening before input slices admitted) := by
  intro cache
  have old := Cache.restrict_below key before.primitive.2
    (Cache.touch before.primitive.2 (rawOpenAddress input slices admitted)) cache
      (Cache.below_touch key before.primitive.2 (rawOpenAddress input slices admitted))
  have gate := opening_entered_local key before.primitive.2 input slices admitted cache
  simp only [afterRawOpening, rawHashCounts, old, ← gate]

/-- The SAME actual commitment query supplies the new current cache domain, including hits and realized address aliases. -/
theorem after_raw_open_domain {n : Nat} (key : CtxKey) (before : RecordState n) (cache : CtxRO.QueryCache)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (slices : RawCtxFrameDecoding.Slices) (admitted : input.context.associatedData.length = 151)
    (held : Cache.Domain key before.primitive.2 cache) (result : CtxDigest × CtxRO.QueryCache)
    (supported : result ∈ support ((ctxRandomOracle (rawOpenAddress input slices admitted key)).run cache)) :
    Cache.Domain key (afterRawOpening before input slices admitted).primitive.2 result.2 := by
  simpa only [afterRawOpening, Cache.Domain, Cache.touch] using
    public_hash_domain key before.primitive.2 cache (rawOpenAddress input slices admitted key).2 held result supported

/-- The actual raw hash reply internally derives the exact complete ordinary World projection and digest-gated entered charge, even when the later AEAD reply is None. -/
theorem after_raw_open_source {n : Nat} (key : CtxKey) (before : RecordState n) (cache : CtxRO.QueryCache)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (slices : RawCtxFrameDecoding.Slices) (admitted : input.context.associatedData.length = 151)
    (held : Cache.Domain key before.primitive.2 cache) (result : CtxDigest × CtxRO.QueryCache)
    (supported : result ∈ support ((ctxRandomOracle (rawOpenAddress input slices admitted key)).run cache)) :
    let previous := projectRecord key cache before
    let hashed := {previous with primitive :=
      ({previous.primitive.1 with
        uniform := previous.primitive.1.uniform + Known.hashBill (rawOpenAddress input slices admitted key).2 cache
        native := Function.update previous.primitive.1.native RawCtxMixedOwner.CallKind.hash (previous.primitive.1.native .hash + 1)},
        result.2)}
    projectRecord key result.2 (afterRawOpening before input slices admitted) =
      if result.1.toList = slices.commitment then
        {hashed with primitive :=
          ({hashed.primitive.1 with native := (Function.update hashed.primitive.1.native RawCtxMixedOwner.CallKind.opening
            (hashed.primitive.1.native .opening + 1))}, result.2)}
      else hashed := by
  have answer := MldsaSharedAuthentication.query_cached (rawOpenAddress input slices admitted key).2 cache result supported
  have old := Cache.restrict_extension key before.primitive.2 cache result.2 held answer.1
  have current := Cache.restrict_current key before.primitive.2 cache held
  have newer : Cache.restrict key (Cache.touch before.primitive.2 (rawOpenAddress input slices admitted))
      result.2 = result.2 :=
    Cache.restrict_current key _ result.2
      (after_raw_open_domain key before cache input slices admitted held result supported)
  have cached : result.2 (rawOpenAddress input slices admitted key) = some result.1 := answer.2
  by_cases matched : result.1.toList = slices.commitment
  all_goals simp [projectRecord, afterRawOpening, rawHashCounts, openingEntered, newer, old, current, cached, matched]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.rawOpenContext' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.rawOpenContext
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.rawOpenAddress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.rawOpenAddress
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_open_input_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_open_input_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_open_address_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_open_address_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.openingEntered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.openingEntered
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_entered_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_entered_cached
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_entered_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_entered_local
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.afterRawOpening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.afterRawOpening
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.after_raw_open_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.after_raw_open_local
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.after_raw_open_domain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.after_raw_open_domain
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.after_raw_open_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.after_raw_open_source
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.rawOpenContext excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RawCtxSourceOpen.baseOpen]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_open_input_source includes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageOpening.selected_key,
  BeaconcryptCore.Computational.RawCtxSelectedMessageOpening.selected_nonce]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.rawOpenAddress excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  _root_.Pqxdh.Crypto.aeadSeal,
  _root_.Pqxdh.Crypto.aeadOpen]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.afterRawOpening includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.touch,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.hashBill,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.openingEntered]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.after_raw_open_source includes [
  BeaconcryptCore.Computational.MldsaSharedAuthentication.query_cached,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_extension,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.after_raw_open_domain]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.after_raw_open_local includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_below,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_entered_local]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.openingEntered excludes [
  BeaconcryptCore.Computational.RawCtxSourceOpen.baseOpen,
  _root_.Pqxdh.Crypto.aeadOpen]
