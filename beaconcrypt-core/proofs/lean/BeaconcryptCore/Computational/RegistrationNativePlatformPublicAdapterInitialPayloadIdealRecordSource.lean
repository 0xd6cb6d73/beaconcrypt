-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler
/-! The ordinary one-key reduction of the actual coin/hash/seal source tree has the exact public random quotient. Its entire known-key store and selected public-request instrumentation remain present; only the selected replay application's bytes are quotiented. -/
open CoreModels Aeneas OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordSource
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys (ReductionState reductionImpl wrapped)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler (Source Public Spec Allowed restrict compile receiveQuery publicQuery)
variable {A : Type}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

noncomputable def receiveReduction : QueryImpl Spec (StateT ReductionState (OracleComp ReceiveSpec))
  | ⟨.inl selected,_⟩ => fun before => do
      let answer ← ReceiveSpec.query selected
      pure (answer, {before with selectedPublic := AdaptiveCtxSharedTarget.nextPublic selected before.selectedPublic})
  | ⟨.inr _,allowed⟩ => False.elim allowed

noncomputable def publicReduction : QueryImpl Public (StateT ReductionState (OracleComp Public)) := fun query before => do
  let answer ← Public.query query
  pure (answer, match query with
    | .hash bytes => {before with selectedPublic := bytes.2 :: before.selectedPublic}
    | _ => before)

private theorem reduction_query (crypto : Pqxdh.Crypto) (query : Spec.Domain) (before : ReductionState) :
    (reductionImpl crypto query.val).run before = (receiveReduction query).run before := by
  rcases query with ⟨selected | known, allowed⟩
  · rfl
  · exact False.elim allowed

/-- Retyping the literal source tree preserves its actual ordinary one-key reduction, including all known histories and public-request instrumentation. -/
theorem reduction_source (crypto : Pqxdh.Crypto) (work : OracleComp Source A)
    (allowed : AllQueriesSatisfy work Allowed) (before : ReductionState) :
    wrapped crypto work before = (simulateQ receiveReduction (restrict work allowed)).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    change (do
      let result ← (reductionImpl crypto query).run before
      wrapped crypto (next result.1) result.2) = _
    rw [reduction_query crypto ⟨query,((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1⟩ before]
    change _ = (do
      let result ← (receiveReduction ⟨query,((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1⟩).run before
      (simulateQ receiveReduction (restrict (next result.1) _)).run result.2)
    exact bind_congr fun result => ih result.1 (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 result.1) result.2

noncomputable def source (decode : RawDecoder) : QueryImpl Spec (StateT (ReductionState × ReceiveState) ProbComp) :=
  ((PqxdhRecordLiftCtxRandom.randomReplayImpl decode).mapStateTBase receiveReduction).flattenStateT

noncomputable def ideal (decode : RawDecoder) :
    QueryImpl Spec (StateT (ReductionState × RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.State) ProbComp) :=
  ((RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.handler decode).mapStateTBase
    (publicReduction ∘ₛ publicQuery)).flattenStateT

def project (before : ReductionState × ReceiveState) :=
  (before.1, RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project before.2)

/-- Every real reduction query has exactly its public random quotient and the same complete reduction poststate. -/
theorem query_source (decode : RawDecoder) (query : Spec.Domain) (before : ReductionState × ReceiveState) :
    Prod.map id project <$> (source decode query).run before = (ideal decode query).run (project before) := by
  rcases query with ⟨selected | known, allowed⟩
  · have actual := RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.query_source decode
      ⟨.inl selected,allowed⟩ before.2
    have mapped := congrArg (Functor.map (fun result => (result.1,
      ({before.1 with selectedPublic := AdaptiveCtxSharedTarget.nextPublic selected before.1.selectedPublic}, result.2)))) actual
    rcases selected with (coin | (hash | input)) | raw
    all_goals try exact False.elim allowed
    all_goals
      simp only [source, ideal, QueryImpl.flattenStateT, QueryImpl.mapStateTBase, QueryImpl.compose,
      receiveReduction, receiveQuery, publicQuery, publicReduction, StateT.run, StateT.mk,
      simulateQ_spec_query, simulateQ_map, map_apply,
      bind_pure_comp, Functor.map_map, project, Prod.map, id_eq, AdaptiveCtxSharedTarget.nextPublic] at mapped ⊢
      convert mapped using 1 <;> rfl
  · exact False.elim allowed

/-- The full admitted adaptive source tree keeps the same full reduction state and public ideal replay state. -/
theorem program_source (decode : RawDecoder) (work : OracleComp Spec A) (before : ReductionState × ReceiveState) :
    Prod.map id project <$> (simulateQ (source decode) work).run before =
      (simulateQ (ideal decode) work).run (project before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ project (query_source decode) work before

/-- Interpreting the actual ordinary one-key reduction in its genuine random experiment is exactly the constructed public ideal source, retaining all reduction histories and terminal outcomes. -/
theorem interpretation (decode : RawDecoder) (crypto : Pqxdh.Crypto) (work : OracleComp Source A)
    (allowed : AllQueriesSatisfy work Allowed) (before : ReductionState) (selected : ReceiveState) :
    (fun result => (result.1, RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project result.2)) <$>
      (simulateQ (PqxdhRecordLiftCtxRandom.randomReplayImpl decode) (wrapped crypto work before)).run selected =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.handler decode)
        ((simulateQ publicReduction (compile work allowed)).run before)).run
          (RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project selected) := by
  rw [reduction_source crypto work allowed before, compile, ← QueryImpl.simulateQ_compose]
  rw [simulateQ_mapStateTBase_run_eq_map_flattenStateT, simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  simp only [Functor.map_map]
  have actual := program_source decode (restrict work allowed) (before, selected)
  have mapped := congrArg (Functor.map (fun result => ((result.1,result.2.1),result.2.2))) actual
  simpa only [source, ideal, project, Functor.map_map, Prod.map, id_eq] using mapped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordSource.reduction_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordSource.reduction_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordSource.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordSource.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordSource.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordSource.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordSource.interpretation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordSource.interpretation
