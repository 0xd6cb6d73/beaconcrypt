-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialShape

/-! Actual first-record query syntax supplies the local invariant restriction internally. Allowed ambient and actual-material seal queries retain every complete Word/CTX prefix field while the temporary Boolean remains explicit. Complete client composition uses the literal client's own certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Each permitted actual query derives its complete post-prefix from the incoming local prefix and genuine support. -/
theorem query_prefix
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (material : Slot) (context : CtxRecordContext) (query : Known.Spec.Domain)
    (allowed : QueryAllowed decode material context query) (seen : Bool)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((Known.Spec.Range query × Bool) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source true decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((queries material context query).run seen).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rcases ctx with ⟨next, ctx⟩
  rcases allowed with ⟨coin, rfl⟩ | ⟨plaintext, rfl⟩
  · apply coin_word_prefix true decode crypto key kdf world stop direction ordinal material context
      (unifSpec.query coin) seen before (next, ctx) held result
    simpa only [simulateQ_spec_query, Known.coin] using supported
  · cases material with
    | hidden nonce =>
        apply account_material_prefix decode crypto key kdf world stop direction ordinal
          (.hidden nonce) context plaintext seen before next ctx held result
        simpa only [sealQuery, queries, Material.sealingCall] using supported
    | known value =>
        apply account_material_prefix decode crypto key kdf world stop direction ordinal
          (.known value) context plaintext seen before next ctx held result
        simpa only [sealQuery, queries, Material.sealingCall, Known.sealCall] using supported


private theorem program_prefix {A : Type}
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (material : Slot) (context : CtxRecordContext) (work : OracleComp Known.Spec A)
    (allowed : AllQueriesSatisfy work (QueryAllowed decode material context)) (seen : Bool)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((A × Bool) × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source true decode crypto key)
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
      have afterQuery := query_prefix decode crypto key kdf world stop direction ordinal
        material context query allowedStep.1 seen before ctx held head headSupport
      exact ih head.1.1.1 (allowed := allowedStep.2 head.1.1.1) (seen := head.1.1.2)
        (before := head.1.2) (ctx := head.2) (held := afterQuery) (result := result) (supported := tailSupport)


/-- Every supported actual full-Word client derives its complete post-prefix using its own literal syntax certificate and actual returned P. -/
theorem word_client_prefix {K E : Type}
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Result K × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source true decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((wordClient decode allocation writer value).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [word_client_run] at supported
  simp only [simulateQ_map, StateT.run_map] at supported
  rw [support_map] at supported
  obtain ⟨body, bodySupported, rfl⟩ := supported
  have bodyPrefix := program_prefix decode crypto key kdf world stop direction ordinal value.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
    ((client decode (platformAllocation allocation) (platformWriter writer) value).run (before.1.1.platform, false))
    (client_queries decode (platformAllocation allocation) (platformWriter writer) value (before.1.1.platform, false))
    false before ctx held body bodySupported
  exact finish_client_prefix key body.2 body.1.1 body.1.2 bodyPrefix

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.query_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.query_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.account_material_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.finish_client_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.query_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_run]
