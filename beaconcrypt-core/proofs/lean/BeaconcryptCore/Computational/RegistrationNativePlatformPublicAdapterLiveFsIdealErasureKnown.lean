-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureOpeningView

/-! Lift the actual selected/known allocation compiler over the original random replay reduction. Known requests and replies remain verbatim; selected erasure retains the same allocation counter and complete reached reduction/replay state. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- The selected interface changes only the already specified plaintext-bearing coordinates. -/
abbrev ErasedKnownSpec (Kept : Type) := ErasedSpec Kept + Known.KnownSpec

/-- Original known inputs retain their full key, decoder and request. -/
def eraseKnownQuery {Kept : Type} (keep : Pqxdh.Bytes → Kept) : Known.Spec.Domain → (ErasedKnownSpec Kept).Domain
  | .inl selected => .inl (eraseQuery keep selected)
  | .inr known => .inr known

/-- Every known reply is unchanged; selected replies use the exact existing dependent erasure. -/
def eraseKnownReply {Kept : Type} (keep : Pqxdh.Bytes → Kept) (query : Known.Spec.Domain) :
    Known.Spec.Range query → (ErasedKnownSpec Kept).Range (eraseKnownQuery keep query) :=
  match query with
  | .inl selected => eraseReply keep selected
  | .inr _ => id

/-- The erased compiler has precisely the original selected and known allocation branches. -/
def erasedKnownCompiler {Kept : Type} :
    QueryImpl (ErasedKnownSpec Kept) (StateT Nat (OracleComp (ErasedDynamicSpec Kept))) :=
  fun query next => match query with
  | .inl selected => do
      let answer ← (ErasedDynamicSpec Kept).query (.inl selected)
      pure (answer, next)
  | .inr known => do
      let answer ← (ErasedDynamicSpec Kept).query (.inr ⟨next, known.key, known.decode, known.request⟩)
      pure (answer, next + 1)

/-- Literal original Known allocation followed by the same production random replay reduction. -/
noncomputable def randomKnownReduction (decode : RawDecoder) (crypto : Pqxdh.Crypto) :
    QueryImpl Known.Spec (StateT (Nat × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) ProbComp) :=
  ((randomReduction decode crypto).mapStateTBase Known.compiler).flattenStateT

/-- The same compiler allocation runs against the existing erased reduction, retaining the complete counter and state. -/
noncomputable def erasedKnownReduction {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) :
    QueryImpl (ErasedKnownSpec Kept) (StateT (Nat × ReductionView Kept) ProbComp) :=
  ((erasedReduction keep decode crypto).mapStateTBase erasedKnownCompiler).flattenStateT

/-- The actual selected/known compiler jointly preserves its exact dependent reply, allocation counter and reached source/replay state. -/
theorem random_known_query_view {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (query : Known.Spec.Domain)
    (next : Nat) (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (eraseKnownReply keep query) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (randomKnownReduction decode crypto query).run (next, before) =
    (erasedKnownReduction keep decode crypto (eraseKnownQuery keep query)).run
      (next, (before.1, receiveView keep before.2)) := by
  have map_apply {A B S : Type} (post : A → B) (work : StateT S ProbComp A) (state : S) :
      (post <$> work) state = (fun result => (post result.1, result.2)) <$> work state :=
    StateT.run_map post work state
  cases query with
  | inl selected =>
    have step := random_reduction_query_view keep fits decode crypto (.inl selected) before
    have mapped := congrArg (Functor.map (fun result => (result.1, (next, result.2)))) step
    simpa [randomKnownReduction, erasedKnownReduction, Known.compiler, erasedKnownCompiler,
      QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run, StateT.mk,
      simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      bind_pure_comp, map_apply, Functor.map_map, eraseKnownQuery, eraseKnownReply, eraseDynamicQuery, eraseDynamicReply] using mapped
  | inr known =>
    have step := random_reduction_query_view keep fits decode crypto
      (.inr ⟨next, known.key, known.decode, known.request⟩) before
    have mapped := congrArg (Functor.map (fun result => (result.1, (next + 1, result.2)))) step
    simpa [randomKnownReduction, erasedKnownReduction, Known.compiler, erasedKnownCompiler,
      QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run, StateT.mk,
      simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      bind_pure_comp, map_apply, Functor.map_map, eraseKnownQuery, eraseKnownReply, eraseDynamicQuery, eraseDynamicReply] using mapped

/-- The actual allocation compiler retains the independent class counter on the original dynamic stamped reduction. -/
noncomputable def stampedKnownReduction {C : Type} (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) :
    QueryImpl Known.Spec (StateT (Nat × (C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))) ProbComp) :=
  ((stampedReduction stamp decode crypto).mapStateTBase Known.compiler).flattenStateT

/-- The erased allocation/compiler keeps both actual counters and invokes only the approved class stamp. -/
noncomputable def erasedStampedKnownReduction {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto) :
    QueryImpl (ErasedKnownSpec Kept) (StateT (Nat × (C × ReductionView Kept)) ProbComp) :=
  ((erasedStampedReduction keep stamp decode crypto).mapStateTBase erasedKnownCompiler).flattenStateT

/-- The original compiled query has one exact joint law with both the allocation and approved class-dependent counter retained verbatim. -/
theorem random_stamped_known_query_view {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (query : Known.Spec.Domain)
    (next : Nat) (before : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (eraseKnownReply keep query) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (stampedKnownReduction stamp decode crypto query).run (next, before) =
    (erasedStampedKnownReduction keep stamp decode crypto (eraseKnownQuery keep query)).run
      (next, (before.1, before.2.1, receiveView keep before.2.2)) := by
  have map_apply {A B S : Type} (post : A → B) (work : StateT S ProbComp A) (state : S) :
      (post <$> work) state = (fun result => (post result.1, result.2)) <$> work state :=
    StateT.run_map post work state
  cases query with
  | inl selected =>
    have step := random_stamped_query_view keep fits stamp respects decode crypto (.inl selected) before
    have mapped := congrArg (Functor.map (fun result => (result.1, (next, result.2)))) step
    simpa [stampedKnownReduction, erasedStampedKnownReduction, Known.compiler, erasedKnownCompiler,
      QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run, StateT.mk,
      simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      bind_pure_comp, map_apply, Functor.map_map, eraseKnownQuery, eraseKnownReply, eraseDynamicQuery, eraseDynamicReply] using mapped
  | inr known =>
    have step := random_stamped_query_view keep fits stamp respects decode crypto
      (.inr ⟨next, known.key, known.decode, known.request⟩) before
    have mapped := congrArg (Functor.map (fun result => (result.1, (next + 1, result.2)))) step
    simpa [stampedKnownReduction, erasedStampedKnownReduction, Known.compiler, erasedKnownCompiler,
      QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run, StateT.mk,
      simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      bind_pure_comp, map_apply, Functor.map_map, eraseKnownQuery, eraseKnownReply, eraseDynamicQuery, eraseDynamicReply] using mapped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ErasedKnownSpec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ErasedKnownSpec
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.eraseKnownQuery' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.eraseKnownQuery
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.eraseKnownReply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.eraseKnownReply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedKnownCompiler' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedKnownCompiler
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.randomKnownReduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.randomKnownReduction
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedKnownReduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedKnownReduction
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_known_query_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_known_query_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.stampedKnownReduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.stampedKnownReduction
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedStampedKnownReduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedStampedKnownReduction
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_stamped_known_query_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_stamped_known_query_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_known_query_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_reduction_query_view]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_stamped_known_query_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_stamped_query_view]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.stampedKnownReduction includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.stampedReduction]
