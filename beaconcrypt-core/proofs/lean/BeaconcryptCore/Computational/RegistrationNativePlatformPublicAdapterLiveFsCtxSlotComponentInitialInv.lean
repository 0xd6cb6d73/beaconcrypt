-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecord
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentAmbient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialInv

/-! The literal first-record client supplies its own restricted-query certificate in component mode. Actual seals have no selected nonce admission; all allocator, writer, Rust, reached-P, private Boolean and complete Word/CTX states remain. Incoming prefix facts are local initialized compiler invariants, not endpoint premises. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private theorem seal_kind_prefix (key : CtxKey)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (kind : RegistrationWorldAgreement.RecordCall)
    (before : State n source P KemSK) (held : PrefixInv key ctx before) :
    PrefixInv key ctx (recordKindState kind false before) := by
  rcases held with ⟨domain, present, native, untouched⟩
  refine ⟨domain, present, ⟨native.1, ?_⟩, untouched⟩
  exact Cache.local_post (A := List RegistrationWorldAgreement.RecordCall)
    (B := List RegistrationWorldAgreement.RecordCall) key before.1.1.server.world.world.primitive.2
    before.1.1.server.world.recordRequests (fun _ calls => calls ++ [kind]) native.2

/-- Every actual component material seal derives the full post-prefix with its original markers and temporary Boolean, without selected nonce admission. -/
theorem initial_account_prefix
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (material : Slot) (context : CtxRecordContext) (plaintext : List UInt8) (seen : Bool)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key (next, ctx) before)
    (result : ((Option CtxRomRecord × Bool) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((accountSeal material context (Material.sealingCall decode material context plaintext)).run seen).run before))).run
        (next, ctx))) :
    PrefixInv key result.2 result.1.2 := by
  rw [account_material_word] at supported
  simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at supported
  obtain ⟨sealed, sealedSupport, tailSupport⟩ := supported
  have afterSeal := record_seal_word_prefix decode crypto key kdf world stop direction ordinal
    material context plaintext before next ctx held sealed sealedSupport
  rcases sealed with ⟨⟨reply, reached⟩, after⟩
  cases reply with
  | none =>
      simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at tailSupport
      subst result
      exact afterSeal
  | some record =>
      simp only [StateT.run] at tailSupport
      subst result
      exact seal_kind_prefix key after .hash _ (seal_kind_prefix key after .seal _ afterSeal)


/-- The original initial-client ambient program retains its exact result and every Word, Boolean and component compiler coordinate. -/
theorem initial_coin_source {A : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (material : Slot) (context : CtxRecordContext) (work : ProbComp A)
    (seen : Bool) (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((simulateQ (queries material context) (simulateQ Known.coin work)).run seen).run before))).run ctx =
      (fun value => (((value, seen), before), ctx)) <$> work := by
  rw [coin_word_run]
  simp only [simulateQ_map, evaluate_ctx]
  rw [StateT.run_map, Component.coin_program_source]
  simp only [Functor.map_map]

/-- Supported actual allocator/writer coin work derives its full post-prefix without a body or postcondition premise. -/
theorem initial_coin_prefix {A : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (material : Slot) (context : CtxRecordContext) (work : ProbComp A)
    (seen : Bool) (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((A × Bool) × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((simulateQ (queries material context) (simulateQ Known.coin work)).run seen).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [initial_coin_source, support_map] at supported
  obtain ⟨value, _reached, rfl⟩ := supported
  exact held


/-- Each permitted actual query derives its complete post-prefix from the incoming local prefix and genuine support. -/
theorem initial_query_prefix
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (material : Slot) (context : CtxRecordContext) (query : Known.Spec.Domain)
    (allowed : QueryAllowed decode material context query) (seen : Bool)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((Known.Spec.Range query × Bool) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((queries material context query).run seen).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rcases ctx with ⟨next, ctx⟩
  rcases allowed with ⟨coin, rfl⟩ | ⟨plaintext, rfl⟩
  · apply initial_coin_prefix decode crypto key kdf world stop direction ordinal material context
      (unifSpec.query coin) seen before (next, ctx) held result
    simpa only [simulateQ_spec_query, Known.coin] using supported
  · cases material with
    | hidden nonce =>
        apply initial_account_prefix decode crypto key kdf world stop direction ordinal
          (.hidden nonce) context plaintext seen before next ctx held result
        set_option backward.isDefEq.respectTransparency false in
          simpa only [sealQuery, queries, Material.sealingCall] using supported
    | known value =>
        apply initial_account_prefix decode crypto key kdf world stop direction ordinal
          (.known value) context plaintext seen before next ctx held result
        set_option backward.isDefEq.respectTransparency false in
          simpa only [sealQuery, queries, Material.sealingCall, Known.sealCall] using supported


private theorem initial_program_prefix {A : Type}
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (material : Slot) (context : CtxRecordContext) (work : OracleComp Known.Spec A)
    (allowed : AllQueriesSatisfy work (QueryAllowed decode material context)) (seen : Bool)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((A × Bool) × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((simulateQ (queries material context) work).run seen).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  induction work using OracleComp.inductionOn generalizing seen before ctx result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact held
  | query_bind query continuation ih =>
      have allowedStep := (allQueriesSatisfy_query_bind_iff _ _ _).mp allowed
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨head, headSupport, tailSupport⟩ := supported
      have afterQuery := initial_query_prefix decode crypto key kdf world stop direction ordinal
        material context query allowedStep.1 seen before ctx held head headSupport
      exact ih head.1.1.1 (allowed := allowedStep.2 head.1.1.1) (seen := head.1.1.2)
        (before := head.1.2) (ctx := head.2) (held := afterQuery) (result := result) (supported := tailSupport)


/-- Every supported actual full-Word client derives its complete post-prefix using its own literal syntax certificate and actual returned P. -/
theorem initial_word_client_prefix {K E : Type}
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Result K × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((wordClient decode allocation writer value).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [word_client_run] at supported
  simp only [simulateQ_map, StateT.run_map] at supported
  rw [support_map] at supported
  obtain ⟨body, bodySupported, rfl⟩ := supported
  have bodyPrefix := initial_program_prefix decode crypto key kdf world stop direction ordinal value.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
    ((client decode (platformAllocation allocation) (platformWriter writer) value).run (before.1.1.platform, false))
    (client_queries decode (platformAllocation allocation) (platformWriter writer) value (before.1.1.platform, false))
    false before ctx held body bodySupported
  exact finish_client_prefix key body.2 body.1.1 body.1.2 bodyPrefix

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_account_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_account_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_coin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_coin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_coin_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_coin_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_query_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_word_client_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_word_client_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_account_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.account_material_word]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_coin_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_word_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.coin_program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_word_client_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_query_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.finish_client_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_word_client_prefix excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_word_hidden_fresh_run]
