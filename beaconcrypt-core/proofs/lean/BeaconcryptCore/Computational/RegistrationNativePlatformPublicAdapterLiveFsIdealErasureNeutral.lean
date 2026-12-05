-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureDriverView

/-! Prefix compilation retains every original reply outside selected raw opening. The generic local restriction must be discharged by actual preparation and driver construction before use in the complete callback. Both original counters, shared state and approved stamp remain in the same joint result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- Prefix calls retain their replies unless they ask the selected raw-opening oracle. -/
def RetainedKnownQuery : Known.Spec.Domain → Prop
  | .inl (.inr _) => False
  | _ => True

/-- Original inputs are translated literally; the excluded raw-opening branch is total but never used by a retained program. -/
def retainedKnownQuery {Kept : Type} (keep : Pqxdh.Bytes → Kept) :
    QueryImpl Known.Spec (OracleComp (ErasedKnownSpec Kept))
  | .inl (.inl (.inl coin)) => (ErasedKnownSpec Kept).query (.inl (.inl (.inl coin)))
  | .inl (.inl (.inr (.inl hash))) => (ErasedKnownSpec Kept).query (.inl (.inl (.inr (.inl hash))))
  | .inl (.inl (.inr (.inr input))) => (ErasedKnownSpec Kept).query (.inl (.inl (.inr (.inr (inputView keep input)))))
  | .inl (.inr _) => pure none
  | .inr known => (ErasedKnownSpec Kept).query (.inr known)

/-- A local allowed-query restriction composes exact same-result state maps through the original adaptive program. -/
theorem retained_state_program_view {I J A S T : Type} {spec : OracleSpec I} {base : OracleSpec J}
    (allowed : I → Prop) (view : S → T) (original : QueryImpl spec (StateT S (OracleComp base)))
    (erased : QueryImpl spec (StateT T (OracleComp base)))
    (leaf : ∀ query, allowed query → ∀ before,
      Prod.map id view <$> (original query).run before = (erased query).run (view before))
    (work : OracleComp spec A) (safe : work.AllQueriesSatisfy allowed) (before : S) :
    Prod.map id view <$> (simulateQ original work).run before = (simulateQ erased work).run (view before) := by
  revert before
  induction work using OracleComp.inductionOn with
  | pure value => intro before; rfl
  | query_bind query next ih =>
      obtain ⟨head, tail⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
      intro before
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      rw [← leaf query head before]
      simp only [bind_map_left]
      apply bind_congr_of_forall_mem_support
      intro result supported
      exact ih result.1 (tail result.1) result.2

/-- Every retained original query has the identical reply and projected complete random replay state. -/
theorem retained_known_query_view {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (query : Known.Spec.Domain)
    (safe : RetainedKnownQuery query) (before : Nat × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map id (Prod.map id (Prod.map id (receiveView keep))) <$>
      (randomKnownReduction decode crypto query).run before =
    (simulateQ (erasedKnownReduction keep decode crypto) (retainedKnownQuery keep query)).run
      ((Prod.map id (Prod.map id (receiveView keep))) before) := by
  rcases before with ⟨next, lower, receive⟩
  have exactQuery := random_known_query_view keep fits decode crypto query next (lower, receive)
  rcases query with ((coin | (hash | input)) | raw) | known
  · simpa only [retainedKnownQuery, eraseKnownQuery, eraseKnownReply, eraseQuery, eraseReply,
      simulateQ_spec_query, Prod.map_apply, id_eq] using exactQuery
  · simpa only [retainedKnownQuery, eraseKnownQuery, eraseKnownReply, eraseQuery, eraseReply,
      simulateQ_spec_query, Prod.map_apply, id_eq] using exactQuery
  · simpa only [retainedKnownQuery, eraseKnownQuery, eraseKnownReply, eraseQuery, eraseReply,
      simulateQ_spec_query, Prod.map_apply, id_eq] using exactQuery
  · exact False.elim safe
  · simpa only [retainedKnownQuery, eraseKnownQuery, eraseKnownReply,
      simulateQ_spec_query, Prod.map_apply, id_eq] using exactQuery

/-- The approved stamp keeps the same original retained query, both counters and joint reached state. -/
theorem retained_stamped_known_query_view {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (query : Known.Spec.Domain)
    (safe : RetainedKnownQuery query) (before : Nat × (C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))) :
    Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (stampedKnownReduction stamp decode crypto query).run before =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto) (retainedKnownQuery keep query)).run
      ((Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) before) := by
  rcases before with ⟨next, counter, lower, receive⟩
  have exactQuery := random_stamped_known_query_view keep fits stamp respects decode crypto query next (counter, lower, receive)
  rcases query with ((coin | (hash | input)) | raw) | known
  · simpa only [retainedKnownQuery, eraseKnownQuery, eraseKnownReply, eraseQuery, eraseReply,
      simulateQ_spec_query, Prod.map_apply, id_eq] using exactQuery
  · simpa only [retainedKnownQuery, eraseKnownQuery, eraseKnownReply, eraseQuery, eraseReply,
      simulateQ_spec_query, Prod.map_apply, id_eq] using exactQuery
  · simpa only [retainedKnownQuery, eraseKnownQuery, eraseKnownReply, eraseQuery, eraseReply,
      simulateQ_spec_query, Prod.map_apply, id_eq] using exactQuery
  · exact False.elim safe
  · simpa only [retainedKnownQuery, eraseKnownQuery, eraseKnownReply,
      simulateQ_spec_query, Prod.map_apply, id_eq] using exactQuery

/-- Every retained free program factors through the actual erased replay state without reconstructing a raw selected reply. -/
theorem retained_known_program_view {Kept A : Type} (keep : Pqxdh.Bytes → Kept)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (work : OracleComp Known.Spec A)
    (safe : work.AllQueriesSatisfy RetainedKnownQuery)
    (before : Nat × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map id (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto) work).run before =
    (simulateQ (erasedKnownReduction keep decode crypto) (simulateQ (retainedKnownQuery keep) work)).run
      ((Prod.map id (Prod.map id (receiveView keep))) before) := by
  rw [← QueryImpl.simulateQ_compose]
  exact retained_state_program_view RetainedKnownQuery _ _ _
    (retained_known_query_view keep fits decode crypto) work safe before

/-- The same retained program law includes the original approved class stamp and its full reached counter. -/
theorem retained_stamped_known_program_view {Kept C A : Type} (keep : Pqxdh.Bytes → Kept)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (work : OracleComp Known.Spec A)
    (safe : work.AllQueriesSatisfy RetainedKnownQuery)
    (before : Nat × (C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))) :
    Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto) work).run before =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto) (simulateQ (retainedKnownQuery keep) work)).run
      ((Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) before) := by
  rw [← QueryImpl.simulateQ_compose]
  exact retained_state_program_view RetainedKnownQuery _ _ _
    (retained_stamped_known_query_view keep fits stamp respects decode crypto) work safe before

/-- Mapping the returned value neither introduces nor deletes an original oracle query. -/
theorem finish_queries_map_iff {I A B : Type} {spec : OracleSpec I}
    (allowed : I → Prop) (post : A → B) (work : OracleComp spec A) :
    (post <$> work).AllQueriesSatisfy allowed ↔ work.AllQueriesSatisfy allowed := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [map_pure, allQueriesSatisfy_pure]
  | query_bind query next ih =>
      rw [map_bind]
      simp only [allQueriesSatisfy_query_bind_iff, ih]

/-- The actual literal per-query programs supply their own target-query restriction through arbitrary adaptive syntax. -/
theorem finish_queries_simulate {I J A : Type} {spec : OracleSpec I} {base : OracleSpec J}
    (allowed : J → Prop) (handler : QueryImpl spec (OracleComp base))
    (leaf : ∀ query, (handler query).AllQueriesSatisfy allowed) (work : OracleComp spec A) :
    (simulateQ handler work).AllQueriesSatisfy allowed := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      exact allQueriesSatisfy_bind (leaf query) ih

/-- A source restriction is consumed locally when each allowed original query has the target restriction. -/
theorem finish_allowed_queries_simulate {I J A : Type} {spec : OracleSpec I} {base : OracleSpec J}
    (allowed : I → Prop) (target : J → Prop) (handler : QueryImpl spec (OracleComp base))
    (leaf : ∀ query, allowed query → (handler query).AllQueriesSatisfy target)
    (work : OracleComp spec A) (safe : work.AllQueriesSatisfy allowed) :
    (simulateQ handler work).AllQueriesSatisfy target := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
      obtain ⟨head, tail⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
      simp only [simulateQ_bind, simulateQ_spec_query]
      exact allQueriesSatisfy_bind (leaf query head) (fun reply => ih reply (tail reply))

/-- Every original StateT query supplies its own target restriction at the actual entering state. -/
theorem finish_queries_state {I J A S : Type} {spec : OracleSpec I} {base : OracleSpec J}
    (allowed : J → Prop) (handler : QueryImpl spec (StateT S (OracleComp base)))
    (leaf : ∀ query before, ((handler query).run before).AllQueriesSatisfy allowed)
    (work : OracleComp spec A) (before : S) :
    ((simulateQ handler work).run before).AllQueriesSatisfy allowed := by
  revert before
  induction work using OracleComp.inductionOn with
  | pure value => intro before; exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
      intro before
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      exact allQueriesSatisfy_bind (leaf query before) (fun actual => ih actual.1 actual.2)

/-- Directional cell requests and all non-raw selected CTX requests are retained prefix calls. -/
def RetainedServiceQuery : ServiceSpec.Domain → Prop
  | .inl _ => True
  | .inr query => RetainedKnownQuery query

/-- The actual fixed-world cell interpretation supplies the retained CTX-query restriction internally. -/
theorem finish_evaluate_retained {A : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : Direction → Nat) (direction : Direction) (position : Nat)
    (work : OracleComp ServiceSpec A) (safe : work.AllQueriesSatisfy RetainedServiceQuery) :
    (simulateQ (evaluateCells crypto world stop direction position) work).AllQueriesSatisfy RetainedKnownQuery := by
  apply finish_allowed_queries_simulate RetainedServiceQuery RetainedKnownQuery _ _ work safe
  intro query permitted
  cases query with
  | inl cell =>
      cases cell <;> exact allQueriesSatisfy_pure _ _
  | inr known =>
      exact (allQueriesSatisfy_query_iff known RetainedKnownQuery).mpr permitted

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RetainedKnownQuery' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RetainedKnownQuery
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retainedKnownQuery' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retainedKnownQuery
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_state_program_view' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_state_program_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_known_query_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_known_query_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_stamped_known_query_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_stamped_known_query_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_known_program_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_known_program_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_stamped_known_program_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_stamped_known_program_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_queries_map_iff' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_queries_map_iff
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_queries_simulate' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_queries_simulate
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_allowed_queries_simulate' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_allowed_queries_simulate
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_queries_state' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_queries_state
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RetainedServiceQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RetainedServiceQuery
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_evaluate_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_evaluate_retained

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_known_program_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_known_query_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_state_program_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_stamped_known_program_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_stamped_known_query_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_state_program_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_evaluate_retained includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_allowed_queries_simulate]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_known_query_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_known_query_view]
