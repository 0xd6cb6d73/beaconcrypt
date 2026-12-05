-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpen
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterCtxTargetFraming
import BeaconcryptCore.Computational.RegistrationBeaconSeed
/-! An ordinary selected-key raw client carries the source-normalized sequence-one Finish observation with its complete post-consumption kernel. The fixed private target framing has no selected key or plaintext. This module proves the exact CTX interpretation and query costs; its actual fromInitial source-factor connection is separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RawCtxSelectedSealConsumer (install)

/-- The selected raw request has no key or proposed plaintext argument. -/
def rawCall (raw : Pqxdh.Bytes) : OracleComp Spec (Option Pqxdh.Bytes) := Spec.query (.inl (.inr raw))

def after (before : SourceState) (target : CtxUnclaimedAcceptance.Target) (cache : CtxRO.QueryCache) : SourceState :=
  install before (RawCtxSharedSourceOpening.retain (before.selected, before.cache)
    (RawCtxCanonicalOpening.afterOpening (AdaptiveCtxSharedModes.canonicalProjection (before.selected, before.cache)) target cache))

/-- One selected raw call is the same actual typed opening, retaining every private hash lookup and all unrelated component histories. -/
theorem raw_source (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (raw : Pqxdh.Bytes) (target : CtxUnclaimedAcceptance.Target) (before : SourceState)
    (decoded : decode raw = some target) :
    (simulateQ (sourceImpl true decode crypto key) (rawCall raw)).run before =
      (fun result => (result.1, after before target result.2)) <$>
        (simulateQ ctxRandomOracle (RawCtxSourceOpen.typedOpen crypto key target.nonce target.context target.record)).run before.cache := by
  change (simulateQ (sourceImpl true decode crypto key)
    (simulateQ RawCtxSelectedSealConsumer.liftSelected (ReceiveSpec.query (.inr raw)))).run before = _
  rw [RawCtxSelectedSealConsumer.lifted_complete, RawCtxSelectedSealConsumer.canonical_complete]
  simp only [simulateQ_spec_query, Functor.map_map]
  change (fun result => (result.1, install before (RawCtxSharedSourceOpening.retain (before.selected, before.cache) result.2))) <$>
    AdaptiveCtxCanonical.canonicalRaw decode crypto key raw (AdaptiveCtxSharedModes.canonicalProjection (before.selected, before.cache)) = _
  rw [RawCtxCanonicalOpening.typedOpen_target]
  simp only [AdaptiveCtxCanonical.canonicalRaw, decoded, after, RawCtxCanonicalOpening.afterOpening,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    map_bind, map_pure, AdaptiveCtxSharedModes.canonicalProjection, AdaptiveCtxSharedHash.install]

/-- Fixed private target framing derives its decoder equation internally, without a key, plaintext or caller decoder receipt. -/
theorem framed_source (crypto : Pqxdh.Crypto) (key : CtxKey)
    (target : CtxUnclaimedAcceptance.Target) (before : SourceState) :
    (simulateQ (sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key)
      (rawCall (RegistrationNativePlatformPublicAdapterCtxTargetFraming.encode target))).run before =
      (fun result => (result.1, after before target result.2)) <$>
        (simulateQ ctxRandomOracle (RawCtxSourceOpen.typedOpen crypto key target.nonce target.context target.record)).run before.cache :=
  raw_source crypto key _ _ target before (RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode_encode target)

open RegistrationBeaconBoundSource (PublicAgreement frame context observe)

noncomputable def finish (descriptor : PublicAgreement) (seed : PqxdhRecordLiftSeed.Seed) (reply : Option Pqxdh.Bytes) :
    RustM RegistrationBeaconRecordExecutor.Result :=
  observe descriptor (PqxdhRecordLiftWorld.kernel .beacon seed) (RawCtxSharedOpeningConsumer.apiReply 1#u64 (context descriptor) reply)

/-- The actual sequence-one source observation uses the complete post-consumption kernel; only the selected nonce and public parsed fields enter its opening query. -/
noncomputable def client (descriptor : PublicAgreement) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) :
    OracleComp Spec (RustM RegistrationBeaconRecordExecutor.Result) :=
  if valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (PqxdhRefinement.absBytes descriptor.binding.associated_data) (frame descriptor) then
    match parsed : RawCtxFrameDecoding.fromPayload (frame descriptor).payload with
    | none => pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩))
    | some slices =>
      let target := RawCtxKeyFreeDecoder.target nonce 1#u64 (frame descriptor)
        (PqxdhRefinement.absBytes descriptor.binding.associated_data) slices parsed valid.2.2
      finish descriptor seed <$> rawCall (RegistrationNativePlatformPublicAdapterCtxTargetFraming.encode target)
  else pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩))

/-- Every malicious or honest actual reached initial opening costs at most one selected raw slot; earlier payload rejection costs zero. -/
theorem client_raw_bound (descriptor : PublicAgreement) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) :
    (client descriptor nonce seed).IsQueryBoundP
      (AdaptiveCtxDynamicKnownBounds.TargetClass AdaptiveCtxReceive.IsRawQuery) 1 := by
  unfold client
  split
  · split
    · exact isQueryBoundP_pure _ _ _
    · simp only [isQueryBoundP_map_iff, rawCall]
      rw [isQueryBoundP_query_iff]
      intro _
      decide
  · exact isQueryBoundP_pure _ _ _

/-- Corrected Finish and its full kernel observation add no selected sealing slot, including malformed or failed openings. -/
theorem client_seal_bound (descriptor : PublicAgreement) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) :
    (client descriptor nonce seed).IsQueryBoundP
      (AdaptiveCtxDynamicKnownBounds.TargetClass AdaptiveCtxQueryBounds.SourceSeal) 0 := by
  unfold client
  split
  · split
    · exact isQueryBoundP_pure _ _ _
    · simp only [isQueryBoundP_map_iff, rawCall]
      rw [isQueryBoundP_query_iff]
      simp only [AdaptiveCtxDynamicKnownBounds.TargetClass, AdaptiveCtxQueryBounds.SourceSeal, false_implies]
  · exact isQueryBoundP_pure _ _ _

/-- The complete sequence-one opening client retains the actual optional plaintext, corrected source completion and full component poststate for every parsed or rejected payload. -/
theorem client_run (crypto : Pqxdh.Crypto) (key : CtxKey)
    (descriptor : PublicAgreement) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : SourceState) :
    (simulateQ (sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key)
      (client descriptor nonce seed)).run before =
    if valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
        (PqxdhRefinement.absBytes descriptor.binding.associated_data) (frame descriptor) then
      match parsed : RawCtxFrameDecoding.fromPayload (frame descriptor).payload with
      | none => pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩), before)
      | some slices =>
        let target := RawCtxKeyFreeDecoder.target nonce 1#u64 (frame descriptor)
          (PqxdhRefinement.absBytes descriptor.binding.associated_data) slices parsed valid.2.2
        (fun result => (finish descriptor seed result.1, after before target result.2)) <$>
          (simulateQ ctxRandomOracle (RawCtxSourceOpen.typedOpen crypto key target.nonce target.context target.record)).run before.cache
    else pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩), before) := by
  by_cases valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (PqxdhRefinement.absBytes descriptor.binding.associated_data) (frame descriptor)
  · simp only [client, dite_eq_left valid]
    split
    · rename_i parsed
      simp only [simulateQ_pure, StateT.run_pure]
    · rename_i slices parsed
      simp only [simulateQ_map, StateT.run_map]
      rw [framed_source]
      simp only [Functor.map_map]
  · simp only [client, dite_eq_right valid, simulateQ_pure, StateT.run_pure]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.raw_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.raw_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.framed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.framed_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client_raw_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client_raw_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client_seal_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client_seal_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client_run
