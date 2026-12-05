-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.PqxdhRecordLiftCtxRandom
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadReceiver
/-! An exact public quotient of the ordinary random CTX source retains length and the assigned-ID prefix while hiding application bytes. Every issued record, prior cache entry, rejected raw lookup and replay is retained. This supplies a public ideal component; actual source Build/Finish and all later callbacks still have to compile through its restricted reply interface. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory
open CtxRomAuth CtxSplitCache CtxIndependentTags AdaptiveCtxReceive AdaptiveCtxReplayDictionary

/-- Only the registration prefix and admitted byte length remain available to public source completion. -/
def payloadView {Byte : Type} (bytes : List Byte) : Nat × List Byte := (bytes.length, bytes.take 8)

structure Issued where
  nonce : CtxNonce
  context : CtxRecordContext
  record : CtxRomRecord
  payload : Nat × Pqxdh.Bytes

def issued (entry : CtxSuccessfulSeal) : Issued :=
  ⟨entry.input.nonce, entry.input.context, entry.record, payloadView entry.input.plaintext⟩

def replay (history : List Issued) (target : CtxUnclaimedAcceptance.Target) : Option (Nat × Pqxdh.Bytes) :=
  (history.find? (fun entry => decide (target.nonce = entry.nonce ∧ target.context.ad = entry.context.ad ∧
    target.record.encode = entry.record.encode))).map Issued.payload

private theorem replay_list (history : List CtxSuccessfulSeal) (target : CtxUnclaimedAcceptance.Target) :
    payloadView <$> ((history.find? (fun entry => decide (target.nonce = entry.input.nonce ∧
      target.context.ad = entry.input.context.ad ∧ target.record.encode = entry.record.encode))).map
      (fun entry => entry.input.plaintext)) = replay (history.map issued) target := by
  induction history with
  | nil => rfl
  | cons entry rest ih =>
    by_cases hit : target.nonce = entry.input.nonce ∧ target.context.ad = entry.input.context.ad ∧ target.record.encode = entry.record.encode
    · simp [replay, issued, hit]
    · simpa [replay, issued, hit] using ih

/-- Exact full-tuple replay commutes with hiding application bytes, for arbitrary prior histories and aliases. -/
theorem replay_source (before : CtxIndependentTagState) (target : CtxUnclaimedAcceptance.Target) :
    payloadView <$> replayPlaintext before target = replay (before.successfulSeals.map issued) target :=
  replay_list before.successfulSeals target

structure State where
  cache : SplitCache
  usedNonces : List CtxNonce
  successfulSeals : List Issued
  publicInputs : List Pqxdh.Bytes
  rawAttempts : Nat
  privateInputs : List Pqxdh.Bytes

def project (before : ReceiveState) : State :=
  ⟨before.ctx.cache, before.ctx.usedNonces, before.ctx.successfulSeals.map issued,
    before.ctx.publicInputs, before.rawAttempts, before.privateInputs⟩

noncomputable def sealPublic (nonce : CtxNonce) (context : CtxRecordContext) (payload : Nat × Pqxdh.Bytes)
    (before : State) : ProbComp (Option CtxRomRecord × State) :=
  if nonce ∈ before.usedNonces then pure (none, before)
  else do
    let body ← $ᵗ (FixedBytes payload.1)
    let tag ← $ᵗ (FixedBytes 16)
    let lookup ← ctxKeyFreeSuffixStep (outerSuffix nonce context tag.toList) before.cache
    let record : CtxRomRecord := ⟨body.toList, tag.toList, tag.toList_length, lookup.1⟩
    pure (some record, { before with
      cache := lookup.2
      usedNonces := nonce :: before.usedNonces
      successfulSeals := ⟨nonce, context, record, payload⟩ :: before.successfulSeals
      privateInputs := outerSuffix nonce context tag.toList :: before.privateInputs })

/-- The ordinary random seal depends on application bytes only through their length and public prefix, while retaining every issued tuple and cache effect. -/
theorem seal_source (input : CtxSealInput) (before : ReceiveState) :
    Prod.map id project <$> PqxdhRecordLiftCtxRandom.randomReceiveSeal input before =
      sealPublic input.nonce input.context (payloadView input.plaintext) (project before) := by
  by_cases used : input.nonce ∈ before.ctx.usedNonces
  · simp only [PqxdhRecordLiftCtxRandom.randomReceiveSeal, used, ite_true, map_pure, sealPublic, project]
    simp only [Prod.map, id_eq]
    rfl
  · simp only [PqxdhRecordLiftCtxRandom.randomReceiveSeal, used, ite_false, sealPublic, project, payloadView]
    simp only [map_bind]
    apply bind_congr
    intro body
    apply bind_congr
    intro tag
    apply bind_congr
    intro lookup
    simp only [map_pure, Prod.map, id_eq, project, CtxIndependentTagState.addSeal, List.map_cons, issued, payloadView]

noncomputable def raw (decode : RawDecoder) (bytes : Pqxdh.Bytes) (before : State) :
    ProbComp (Option (Nat × Pqxdh.Bytes) × State) :=
  match decode bytes with
  | none => pure (none, { before with rawAttempts := before.rawAttempts + 1 })
  | some target => do
    let lookup ← ctxKeyFreeSuffixStep (outerSuffix target.nonce target.context target.record.tag) before.cache
    pure (replay before.successfulSeals target, { before with
      cache := lookup.2
      rawAttempts := before.rawAttempts + 1
      privateInputs := outerSuffix target.nonce target.context target.record.tag :: before.privateInputs })

/-- Malformed, modified and replayed raw requests preserve their actual lookup effects and have exactly the quotient reply; no key, plaintext or honest-packet premise is supplied. -/
theorem raw_source (decode : RawDecoder) (bytes : Pqxdh.Bytes) (before : ReceiveState) :
    Prod.map (Option.map payloadView) project <$> replayRaw decode bytes before = raw decode bytes (project before) := by
  cases parsed : decode bytes with
  | none => simp only [replayRaw, raw, parsed, map_pure, Prod.map, Option.map_none, project]
  | some target =>
    simp only [replayRaw, raw, parsed, project, map_bind]
    apply bind_congr
    intro lookup
    simp only [map_pure, Prod.map, project]
    rw [show Option.map payloadView (replayPlaintext before.ctx target) = _ from replay_source before.ctx target]

noncomputable def publicHash (query : CtxRO.Domain) (before : State) : ProbComp (CtxDigest × State) := do
  let result ← (ctxRandomOracle query).run before.cache.publicCache
  pure (result.1, { before with
    cache := { before.cache with publicCache := result.2 }
    publicInputs := query.2 :: before.publicInputs })

/-- The public half of the same ideal dictionary preserves the entire application-erased source state. -/
theorem hash_source (query : CtxRO.Domain) (before : ReceiveState) :
    Prod.map id project <$> PqxdhRecordLiftCtxRandom.publicReceive query before = publicHash query (project before) := by
  simp only [PqxdhRecordLiftCtxRandom.publicReceive, ctxIndependentPublicOracle, publicHash, StateT.run,
    map_bind, bind_assoc, pure_bind]
  apply bind_congr
  intro result
  simp only [map_pure, Prod.map, id_eq, project, CtxIndependentTagState.addPublic]

/-- Equal-length application alternatives under the same ID prefix issue the same public ideal seal command. -/
theorem seal_equal (nonce : CtxNonce) (context : CtxRecordContext) (left right : Pqxdh.Bytes)
    (sameLength : left.length = right.length) (samePrefix : left.take 8 = right.take 8) (before : State) :
    sealPublic nonce context (payloadView left) before = sealPublic nonce context (payloadView right) before := by
  rw [show payloadView left = payloadView right from Prod.ext sameLength samePrefix]

/-- The quotient reply is sufficient for the actual corrected Finish public control/binding/kernel result. -/
theorem finish_public (pending : registration.BeaconRecordAead) (left right : Slice U8)
    (same : payloadView left.val = payloadView right.val) :
    RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.publicFinish (pending.finish (.Some left)) =
      RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.publicFinish (pending.finish (.Some right)) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.finish_public_equal pending left right
    (congrArg Prod.fst same) (congrArg Prod.snd same)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.replay_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.replay_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.seal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.seal_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.raw_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.raw_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.hash_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.hash_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.seal_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.seal_equal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.finish_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.finish_public
