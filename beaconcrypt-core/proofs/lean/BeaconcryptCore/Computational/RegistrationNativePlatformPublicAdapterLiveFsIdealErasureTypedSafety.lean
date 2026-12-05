-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureTypedRecords
/-! Local query safety follows the actual observation lift and the existing proof-indexed allowed-program evaluator. Concrete typed endpoints discharge the leaf conditions internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}
variable {I : Type} {base : OracleSpec I}

theorem typed_lift_queries {A : Type}
    (work : StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) A)
    (before : ObservedViewType n source P KemSK) :
    ((erasedLiftObserved work).run before).AllQueriesSatisfy RetainedServiceQuery ↔
      (work.run before.2).AllQueriesSatisfy RetainedServiceQuery := by
  rw [typed_erased_lift_step]
  exact finish_queries_map_iff RetainedServiceQuery
    (fun result => (result.1, (before.1, result.2))) (work.run before.2)

/-- The existing allowed evaluator preserves a local query restriction when each actually allowed callback does, at every reached state. Concrete Create work supplies all these facts internally. -/
theorem typed_eval_allowed_queries {ι A S : Type} {spec : OracleSpec ι}
    (allowed : ι → Prop) (target : ServiceSpec.Domain → Prop)
    (handler : (query : ι) → allowed query → StateT S (OracleComp ServiceSpec) (spec query))
    (leaf : ∀ query good state, ((handler query good).run state).AllQueriesSatisfy target)
    (work : OracleComp spec A) (good : work.AllQueriesSatisfy allowed) (before : S) :
    ((evalAllowed allowed handler work good).run before).AllQueriesSatisfy target := by
  refine OracleComp.recOn
    (motive := fun program => ∀ valid state,
      ((evalAllowed allowed handler program valid).run state).AllQueriesSatisfy target)
    work ?_ ?_ good before
  · intro value valid state
    exact allQueriesSatisfy_pure (value, state) target
  · intro query next ih valid state
    have validBind : (liftM (spec.query query) >>= next).AllQueriesSatisfy allowed := valid
    change ((evalAllowed allowed handler (liftM (spec.query query) >>= next) validBind).run state).AllQueriesSatisfy target
    rw [evalAllowed_query, StateT.run_bind]
    let facts := (allQueriesSatisfy_query_bind_iff query next allowed).mp validBind
    exact allQueriesSatisfy_bind (leaf query facts.1 state)
      (fun result => ih result.1 (facts.2 result.1) result.2)

/-- Actual Known-to-Service injection retains exactly the existing local restriction. -/
theorem typed_ctx_queries_retained {A : Type} (work : OracleComp Known.Spec A)
    (safe : work.AllQueriesSatisfy RetainedKnownQuery) :
    (simulateQ ctxQueries work).AllQueriesSatisfy RetainedServiceQuery := by
  apply finish_allowed_queries_simulate RetainedKnownQuery RetainedServiceQuery ctxQueries
  · intro query good
    exact (allQueriesSatisfy_query_iff (spec := ServiceSpec) (.inr query) RetainedServiceQuery).2 good
  · exact safe

/-- The actual uniform-query injection never selects a raw opening. -/
theorem typed_coin_queries {A : Type} (work : ProbComp A) :
    (simulateQ Known.coin work).AllQueriesSatisfy RetainedKnownQuery := by
  apply finish_queries_simulate RetainedKnownQuery Known.coin
  intro query
  exact (allQueriesSatisfy_query_iff (spec := Known.Spec) (.inl (.inl (.inl query))) RetainedKnownQuery).2 True.intro

theorem typed_sampled_queries {A : Type} (work : ProbComp A) (before : PrimitiveStateType n) :
    ((sampledPrimitive work).run before).AllQueriesSatisfy RetainedServiceQuery := by
  dsimp only [sampledPrimitive, StateT.run]
  apply allQueriesSatisfy_bind
  · exact typed_ctx_queries_retained _ (typed_coin_queries _)
  · intro result
    exact allQueriesSatisfy_pure _ _

theorem typed_hash_primitive_queries (bytes : Pqxdh.Bytes) (before : PrimitiveStateType n) :
    ((hashPrimitive bytes).run before).AllQueriesSatisfy RetainedServiceQuery := by
  dsimp only [hashPrimitive, StateT.run]
  apply allQueriesSatisfy_bind
  · apply typed_ctx_queries_retained
    exact (allQueriesSatisfy_query_iff (spec := Known.Spec)
      (.inl (.inl (.inr (.inl ((), bytes))))) RetainedKnownQuery).2 True.intro
  · intro digest
    exact allQueriesSatisfy_pure _ _

/-- The primitive return map preserves safety of its actual supplied program; it does not assert arbitrary primitive work is safe. -/
theorem typed_erased_primitive_queries {A : Type}
    (work : StateT (PrimitiveStateType n) (OracleComp ServiceSpec) A)
    (before : SlotViewType n source P KemSK) :
    ((erasedPrimitiveWork work).run before).AllQueriesSatisfy RetainedServiceQuery ↔
      (work.run before.1.1.1.world.world.primitive).AllQueriesSatisfy RetainedServiceQuery := by
  dsimp only [erasedPrimitiveWork, StateT.run]
  exact finish_queries_map_iff RetainedServiceQuery _ _

theorem typed_erased_coins_queries (coin : unifSpec.Domain) (before : SlotViewType n source P KemSK) :
    ((erasedBeaconCoins coin).run before).AllQueriesSatisfy RetainedServiceQuery := by
  dsimp only [erasedBeaconCoins, StateT.run]
  apply (finish_queries_map_iff RetainedServiceQuery _ _).2
  apply (typed_erased_primitive_queries _ before).2
  exact typed_sampled_queries _ _

theorem typed_erased_hash_queries (bytes : Pqxdh.Bytes) (before : SlotViewType n source P KemSK) :
    ((erasedHashWord bytes).run before).AllQueriesSatisfy RetainedServiceQuery := by
  dsimp only [erasedHashWord, StateT.run]
  apply (finish_queries_map_iff RetainedServiceQuery _ _).2
  apply (typed_erased_primitive_queries _ before).2
  exact typed_hash_primitive_queries _ _

theorem typed_erased_append_queries (before : SlotViewType n source P KemSK) :
    ((erasedAppendFresh (source := source)).run before).AllQueriesSatisfy RetainedServiceQuery := by
  dsimp only [erasedAppendFresh, StateT.run]
  apply (finish_queries_map_iff RetainedServiceQuery _ _).2
  dsimp only [erasedAppendFreshRaw, StateT.run]
  exact allQueriesSatisfy_pure _ _

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_lift_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_lift_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_eval_allowed_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_eval_allowed_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_ctx_queries_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_ctx_queries_retained
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_coin_queries' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_coin_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_sampled_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_sampled_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hash_primitive_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hash_primitive_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_primitive_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_primitive_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_coins_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_coins_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_hash_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_hash_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_append_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_append_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_lift_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_lift_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_queries_map_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_eval_allowed_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.evalAllowed_query]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_ctx_queries_retained includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_allowed_queries_simulate]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_coin_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_queries_simulate]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_sampled_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_ctx_queries_retained,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_coin_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hash_primitive_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_ctx_queries_retained]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_primitive_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_queries_map_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_coins_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_primitive_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_sampled_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_hash_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_primitive_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hash_primitive_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_append_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_queries_map_iff]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
