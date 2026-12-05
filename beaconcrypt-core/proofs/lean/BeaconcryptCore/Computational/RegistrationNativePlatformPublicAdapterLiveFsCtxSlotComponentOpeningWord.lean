-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentOpeningHash

/-! The actual compound opening commits only its reached current World, retaining the complete Native, provider, permanent root receipts, each receipt's own cache cut and root cache. Actual same-query support supplies every new-domain/extension fact; complete prefix preservation retains the initialized future-known invariant. Conditional local Beacon record markers and the final controller are separate composition work. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The literal compound payload callback commits only the actual returned World over the complete reached Word. -/
noncomputable def payloadWord (material : Slot) (prepared : U64)
    (payload : Slice U8) (context : record.OpenFrameContext) : ServiceM n source P KemSK (Option Pqxdh.Bytes) :=
  worldWork (payloadWorld material prepared payload context)

/-- Exact tuple transport retains the complete actual World/CTX callback result and every other Word coordinate. -/
theorem payload_word_run (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (material : Slot) (prepared : U64) (payload : Slice U8) (context : record.OpenFrameContext)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal) ((payloadWord material prepared payload context).run before))).run ctx =
      (fun result => ((result.1.1, replaceRecord result.1.2 before), result.2)) <$>
        (simulateQ (Component.source decode crypto key)
          (simulateQ (evaluateCells kdf world stop direction ordinal)
            ((payloadWorld material prepared payload context).run before.1.1.server.world.world))).run ctx := by
  rw [payloadWord, world_work_run]
  simp only [simulateQ_map, StateT.run_map]

private theorem replace_payload_native_local (key : CtxKey) (material : Slot)
    (prepared : U64) (context : record.OpenFrameContext) (before : State n source P KemSK)
    (held : NativeLocal key before.1.1) :
    NativeLocal key (replaceRecord (afterPayloadHash material prepared context before.1.1.server.world.world) before).1.1 :=
  ⟨after_payload_hash_local key material prepared context before.1.1.server.world.world,
    Cache.local_mono key before.1.1.server.world.world.primitive.2
      (Cache.touch before.1.1.server.world.world.primitive.2 (payloadAddress material prepared context))
      before.1.1.server.world.recordRequests
      (Cache.below_touch key before.1.1.server.world.world.primitive.2 (payloadAddress material prepared context)) held.2⟩

/-- Actual opening support internally restores every old receipt's own cache/Native/provider/root coordinates at the reached current World. -/
theorem payload_word_frame (key : CtxKey) (material : Slot) (prepared : U64)
    (payload : Slice U8) (ad : Array U8 151#usize) (sender : U64) (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame payload ad sender = .ok (.Some context))
    (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key (next, ctx) before)
    (result : (Option Pqxdh.Bytes × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((payloadWord material prepared payload context).run before))).run (next, ctx))) :
    projectState key result.2.2.cache result.1.2 =
      replaceSourceRecord (projectRecord key result.2.2.cache result.1.2.1.1.server.world.world)
        (projectState key ctx.cache before) := by
  rw [payload_word_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  have facts := payload_world_cached key material prepared payload ad sender context admitted crypto kdf world stop direction ordinal
    before.1.1.server.world.world next ctx held.1 raw reached
  exact replace_record_source key ctx.cache raw.2.2.cache raw.1.2 before
    held.1 facts.2.1 held.2.1 facts.2.2.1 held.2.2.1.2

/-- Every actual admitted compound opening derives complete supported Prefix preservation internally, including absent plaintext and all old receipts. -/
theorem payload_word_prefix (key : CtxKey) (material : Slot) (prepared : U64)
    (payload : Slice U8) (ad : Array U8 151#usize) (sender : U64) (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame payload ad sender = .ok (.Some context))
    (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key (next, ctx) before)
    (result : (Option Pqxdh.Bytes × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((payloadWord material prepared payload context).run before))).run (next, ctx))) :
    PrefixInv key result.2 result.1.2 := by
  have untouched : Known.Untouched result.2 :=
    simulateQ_run_preserves_inv_of_query
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      Known.Untouched (Component.source_preserves RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal) ((payloadWord material prepared payload context).run before))
      (next, ctx) held.2.2.2 result supported
  rw [payload_word_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  obtain ⟨same, newer, extension, _answer⟩ :=
    payload_world_cached key material prepared payload ad sender context admitted crypto kdf world stop direction ordinal
      before.1.1.server.world.world next ctx held.1 raw reached
  change PrefixInv key raw.2 (replaceRecord raw.1.2 before)
  rw [same] at newer ⊢
  refine ⟨newer, ⟨Cache.domain_present key _ _ newer, ?_⟩,
    replace_payload_native_local key material prepared context before held.2.2.1, untouched⟩
  intro entry member
  exact Cache.present_mono key _ ctx.cache raw.2.2.cache (held.2.1.2 entry member) extension

/-- Malformed protected payloads reject before any component query and retain the complete Word unchanged. -/
theorem payload_word_rejected (material : Slot) (prepared : U64) (payload : Slice U8)
    (context : record.OpenFrameContext)
    (malformed : RawCtxFrameDecoding.fromPayload (TranscriptAuthParts.absSlice payload) = none) :
    (payloadWord material prepared payload context : ServiceM n source P KemSK (Option Pqxdh.Bytes)) = pure none := by
  have rejected := Material.opening_rejected (payloadInput material prepared payload context) (Or.inl malformed)
  funext before
  simp only [payloadWord, worldWork, nativeWork, StateT.run, payloadWorld, payloadCall, rejected.1,
    simulateQ_pure, pure_bind, malformed, map_pure]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_word_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_word_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_word_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_word_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_word_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_word_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_word_rejected

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_word_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.world_work_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_word_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_world_cached,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replace_record_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_world_cached,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_preserves,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.present_mono]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_word_rejected includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.opening_rejected]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadWord excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.hash,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.publicHash,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source]
