-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureKeep
import BeaconcryptCore.Computational.PqxdhRecordLiftCtxRandom
/-! The selected random-replay state keeps every cache, nonce, ciphertext, context, public input, raw-attempt counter and private input. Only selected seal-log plaintexts use the approved kept view. Raw replay lookup has that same projected value, without changing its match predicate or list order. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth CtxIndependentTags CtxSplitCache AdaptiveCtxReceive

/-- All selected sealing input coordinates, with only its plaintext mapped through keep. -/
abbrev InputView (K : Type) := CtxNonce × CtxRecordContext × K

/-- The whole original ciphertext is retained alongside its selected input view. -/
abbrev SealView (K : Type) := InputView K × CtxRomRecord

/-- The random-replay CTX state retains all original coordinates outside the selected plaintexts. -/
abbrev CtxView (K : Type) := SplitCache × List CtxNonce × List (SealView K) × List Pqxdh.Bytes

/-- The complete receive carrier also retains raw attempts and all private inputs. -/
abbrev ReplayView (K : Type) := CtxView K × Nat × List Pqxdh.Bytes

/-- Only the selected input's whole plaintext is projected. -/
def inputView {K : Type} (keep : Pqxdh.Bytes → K) (input : CtxSealInput) : InputView K :=
  (input.nonce, input.context, keep input.plaintext)

/-- Successful-seal order and every ciphertext byte are preserved. -/
def sealView {K : Type} (keep : Pqxdh.Bytes → K) (entry : CtxSuccessfulSeal) : SealView K :=
  (inputView keep entry.input, entry.record)

/-- The concrete selected seal log is the only changed CTX coordinate. -/
def ctxView {K : Type} (keep : Pqxdh.Bytes → K) (before : CtxIndependentTagState) : CtxView K :=
  (before.cache, before.usedNonces, before.successfulSeals.map (sealView keep), before.publicInputs)

/-- Complete raw-receive state projection, retaining the actual counters and dictionaries. -/
def receiveView {K : Type} (keep : Pqxdh.Bytes → K) (before : ReceiveState) : ReplayView K :=
  (ctxView keep before.ctx, before.rawAttempts, before.privateInputs)

/-- Replay matches the original nonce, associated data and encoded ciphertext before returning keep. -/
def lookupView {K : Type} (target : CtxUnclaimedAcceptance.Target) (before : CtxView K) : Option K :=
  (before.2.2.1.find? (fun entry => decide
    (target.nonce = entry.1.1 ∧ target.context.ad = entry.1.2.1.ad ∧ target.record.encode = entry.2.encode))).map
    (fun entry => entry.1.2.2)

/-- The actual raw lookup returns exactly the same selected log value through keep. -/
theorem replay_lookup_view {K : Type} (keep : Pqxdh.Bytes → K)
    (before : CtxIndependentTagState) (target : CtxUnclaimedAcceptance.Target) :
    (AdaptiveCtxReplayDictionary.replayPlaintext before target).map keep = lookupView target (ctxView keep before) := by
  simp [AdaptiveCtxReplayDictionary.replayPlaintext, lookupView, ctxView, sealView, inputView, List.find?_map, Function.comp_def]
  rfl

/-- Adding a selected seal changes only the original cache, used nonce and projected log head. -/
theorem add_seal_view {K : Type} (keep : Pqxdh.Bytes → K) (before : CtxIndependentTagState)
    (entry : CtxSuccessfulSeal) (cache : SplitCache) :
    ctxView keep (before.addSeal entry cache) =
      (cache, entry.input.nonce :: before.usedNonces, sealView keep entry :: before.successfulSeals.map (sealView keep), before.publicInputs) := rfl

/-- The canonical raw handler uses only the projected replay dictionary and retained lookup state. -/
noncomputable def erasedRaw {K : Type} (decode : RawDecoder) (raw : Pqxdh.Bytes)
    (before : ReplayView K) : ProbComp (Option K × ReplayView K) := do
  match decode raw with
  | none => pure (none, (before.1, before.2.1 + 1, before.2.2))
  | some target =>
    let (_, cache) ← CtxIndependentTags.ctxKeyFreeSuffixStep
      (outerSuffix target.nonce target.context target.record.tag) before.1.1
    pure (lookupView target before.1,
      ((cache, before.1.2.1, before.1.2.2.1, before.1.2.2.2), before.2.1 + 1,
        outerSuffix target.nonce target.context target.record.tag :: before.2.2))

/-- The actual raw reply and complete reached receive state project jointly to the canonical erased handler. -/
theorem random_raw_view {K : Type} (keep : Pqxdh.Bytes → K) (decode : RawDecoder)
    (raw : Pqxdh.Bytes) (before : ReceiveState) :
    (fun result => (result.1.map keep, receiveView keep result.2)) <$>
      AdaptiveCtxReplayDictionary.replayRaw decode raw before = erasedRaw decode raw (receiveView keep before) := by
  cases found : decode raw <;>
    simp [AdaptiveCtxReplayDictionary.replayRaw, erasedRaw, found, receiveView, ctxView,
      replay_lookup_view]

/-- Public hashing retains the complete erased log and all receive counters. -/
noncomputable def erasedPublic {K : Type} (query : CtxRO.Domain) (before : ReplayView K) :
    ProbComp (CtxDigest × ReplayView K) := do
  let (digest, publicCache) ← (ctxRandomOracle query).run before.1.1.publicCache
  let cache := { before.1.1 with publicCache := publicCache }
  pure (digest, ((cache, before.1.2.1, before.1.2.2.1, query.2 :: before.1.2.2.2), before.2.1, before.2.2))

/-- Public hashing projects the actual digest and complete reached state jointly. -/
theorem random_public_view {K : Type} (keep : Pqxdh.Bytes → K) (query : CtxRO.Domain) (before : ReceiveState) :
    Prod.map id (receiveView keep) <$> PqxdhRecordLiftCtxRandom.publicReceive query before =
      erasedPublic query (receiveView keep before) := by
  simp only [PqxdhRecordLiftCtxRandom.publicReceive, StateT.run, CtxIndependentTags.ctxIndependentPublicOracle, erasedPublic,
    CtxIndependentTagState.addPublic, receiveView, ctxView, bind_pure_comp, Functor.map_map, Prod.map_apply, id_eq]

/-- The length of any representative of a kept plaintext value, zero outside the image. -/
noncomputable def lengthFor {K : Type} (keep : Pqxdh.Bytes → K) (value : K) : Nat :=
  @dite Nat (∃ plaintext, keep plaintext = value) (Classical.propDecidable _)
    (fun found => (Classical.choose found).length) (fun _ => 0)

/-- Fits makes the chosen erased length exactly the actual plaintext length. -/
theorem lengthFor_actual {K : Type} (keep : Pqxdh.Bytes → K) {direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction}
    {position : Nat} (fits : Fits keep direction position) (plaintext : Pqxdh.Bytes) :
    lengthFor keep (keep plaintext) = plaintext.length := by
  simpa only [lengthFor, dite_eq_left (show ∃ other, keep other = keep plaintext from ⟨plaintext, rfl⟩)] using
    fits_length fits (Classical.choose_spec (show ∃ other, keep other = keep plaintext from ⟨plaintext, rfl⟩))

/-- The complete selected seal step at an explicit sampling length. -/
noncomputable def erasedSealAt {K : Type} (size : Nat) (input : InputView K)
    (before : ReplayView K) : ProbComp (Option CtxRomRecord × ReplayView K) :=
  if input.1 ∈ before.1.2.1 then pure (none, before)
  else do
    let body ← $ᵗ (FixedBytes size)
    let tag ← $ᵗ (FixedBytes 16)
    let lookup ← ctxKeyFreeSuffixStep (outerSuffix input.1 input.2.1 tag.toList) before.1.1
    let record : CtxRomRecord := ⟨body.toList, tag.toList, tag.toList_length, lookup.1⟩
    pure (some record,
      ((lookup.2, input.1 :: before.1.2.1, (input, record) :: before.1.2.2.1, before.1.2.2.2),
        before.2.1, outerSuffix input.1 input.2.1 tag.toList :: before.2.2))

/-- Canonical selected sealing obtains its length only from the kept value. -/
noncomputable def erasedSeal {K : Type} (keep : Pqxdh.Bytes → K) (input : InputView K)
    (before : ReplayView K) : ProbComp (Option CtxRomRecord × ReplayView K) :=
  erasedSealAt (lengthFor keep input.2.2) input before

/-- At the actual length, the complete reply/state projection is structural. -/
theorem random_seal_at_view {K : Type} (keep : Pqxdh.Bytes → K) (input : CtxSealInput) (before : ReceiveState) :
    Prod.map id (receiveView keep) <$> PqxdhRecordLiftCtxRandom.randomReceiveSeal input before =
      erasedSealAt input.plaintext.length (inputView keep input) (receiveView keep before) := by
  by_cases used : input.nonce ∈ before.ctx.usedNonces <;>
    simp [PqxdhRecordLiftCtxRandom.randomReceiveSeal, erasedSealAt, inputView, receiveView, ctxView,
      used, sealView, CtxIndependentTagState.addSeal]

/-- Random selected sealing has the canonical joint reply/state law for every fits view. -/
theorem random_seal_view {K : Type} (keep : Pqxdh.Bytes → K) {direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction}
    {position : Nat} (fits : Fits keep direction position) (input : CtxSealInput) (before : ReceiveState) :
    Prod.map id (receiveView keep) <$> PqxdhRecordLiftCtxRandom.randomReceiveSeal input before =
      erasedSeal keep (inputView keep input) (receiveView keep before) := by
  simpa only [erasedSeal, inputView, lengthFor_actual keep fits] using random_seal_at_view keep input before

/-- The erased receive interface changes only selected-seal inputs and raw plaintext replies. -/
abbrev ErasedSpec (K : Type) :=
  (unifSpec + (CtxRO + (InputView K →ₒ Option CtxRomRecord))) + (Pqxdh.Bytes →ₒ Option K)

/-- Every original receive query has its exact kept input coordinates. -/
def eraseQuery {K : Type} (keep : Pqxdh.Bytes → K) : ReceiveSpec.Domain → (ErasedSpec K).Domain
  | .inl (.inl coin) => .inl (.inl coin)
  | .inl (.inr (.inl hash)) => .inl (.inr (.inl hash))
  | .inl (.inr (.inr input)) => .inl (.inr (.inr (inputView keep input)))
  | .inr raw => .inr raw

/-- The raw receive plaintext alone is mapped through keep; all other replies are retained. -/
def eraseReply {K : Type} (keep : Pqxdh.Bytes → K) (query : ReceiveSpec.Domain) :
    ReceiveSpec.Range query → (ErasedSpec K).Range (eraseQuery keep query) :=
  match query with
  | .inl (.inl _) => id
  | .inl (.inr (.inl _)) => id
  | .inl (.inr (.inr _)) => id
  | .inr _ => Option.map keep

/-- The canonical random-replay handler reads only the erased query and full projected state. -/
noncomputable def erasedImpl {K : Type} (keep : Pqxdh.Bytes → K) (decode : RawDecoder) :
    QueryImpl (ErasedSpec K) (StateT (ReplayView K) ProbComp) := fun query before =>
  match query with
  | .inl (.inl coin) => do
      let answer ← unifSpec.query coin
      pure (answer, before)
  | .inl (.inr (.inl hash)) => erasedPublic hash before
  | .inl (.inr (.inr input)) => erasedSeal keep input before
  | .inr raw => erasedRaw decode raw before

/-- Every receive query has one joint reply and full reached-state equality under the fits view. -/
theorem random_query_view {K : Type} (keep : Pqxdh.Bytes → K)
    {direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction} {position : Nat}
    (fits : Fits keep direction position) (decode : RawDecoder) (query : ReceiveSpec.Domain) (before : ReceiveState) :
    Prod.map (eraseReply keep query) (receiveView keep) <$>
        PqxdhRecordLiftCtxRandom.randomReplayImpl decode query before =
      erasedImpl keep decode (eraseQuery keep query) (receiveView keep before) := by
  rcases query with ((coin | (hash | input)) | raw)
  · simp [PqxdhRecordLiftCtxRandom.randomReplayImpl, erasedImpl, eraseQuery, eraseReply,
      bind_pure_comp, Functor.map_map]
  · exact random_public_view keep hash before
  · exact random_seal_view keep fits input before
  · exact random_raw_view keep decode raw before

#guard_full_output_values ctxView includes [sealView, List.map]
#guard_full_output_values lookupView includes [List.find?]
#guard_full_output_values erasedImpl includes [erasedRaw, erasedPublic, erasedSeal]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.InputView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.InputView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.SealView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.SealView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.CtxView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.CtxView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ReplayView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ReplayView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.inputView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.inputView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sealView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sealView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ctxView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ctxView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.receiveView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.receiveView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.lookupView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.lookupView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.replay_lookup_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.replay_lookup_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.add_seal_view' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.add_seal_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRaw
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_raw_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_raw_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPublic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPublic
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_public_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_public_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.lengthFor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.lengthFor
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.lengthFor_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.lengthFor_actual
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSeal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_seal_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_seal_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSealAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSealAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_seal_at_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_seal_at_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ErasedSpec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ErasedSpec
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.eraseQuery' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.eraseQuery
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.eraseReply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.eraseReply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedImpl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedImpl
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_query_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_query_view
