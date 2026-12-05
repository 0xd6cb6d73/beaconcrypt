-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationRecordPrimitives
import BeaconcryptCore.Computational.RawCtxKdfRequestTable
/-! Initial64 and ongoing76 callbacks query the shared complete76 table at their distinct initial45 and message48 input/info addresses. Noncanonical initial labels retain their original fallback. Production interpretation recovers actual initial-record and native callbacks with the same complete auxiliary/CTX state. This source reification does not replace fixed HKDF by a random table or establish hidden-cell independence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCells
open PqxdhJointKdf PqxdhJointKdfGame
open RawCtxKdfRequestTable (address initialAddress fullResponse initialResponse)
abbrev Leaf := RegistrationRecordPrimitives.Spec + RawCtxMixedOwner.NativeSpec
abbrev Spec := Leaf + JointKdfRO
variable {Auxiliary Value : Type}

noncomputable def compile : QueryImpl Leaf (OracleComp Spec) := by
  classical
  exact fun query => match query with
    | .inl (.initialKdf request) =>
        if request.info = ratchet.INITIAL_RATCHET_INFO then
          (fun output => .Some (initialResponse output)) <$> Spec.query (.inr (initialAddress request))
        else Spec.query (.inl (.inl (.initialKdf request)))
    | .inl (.ratchetKdf request) =>
        (fun output => .Some (fullResponse output)) <$> Spec.query (.inr (address request))
    | .inr (.inl request) => fullResponse <$> Spec.query (.inr (address request))
    | query => Spec.query (.inl query)

noncomputable def leaf (source : FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer) :
    QueryImpl Leaf (StateT (RawCtxSharedPrimitive.SharedState Auxiliary) ProbComp) :=
  RegistrationRecordPrimitives.implementation (Auxiliary := Auxiliary) source writer +
    RawCtxMixedShared.sharedImpl (Auxiliary := Auxiliary) source.crypto writer (RawCtxSourceHkdf.kdfImpl source)

/-- Every actual initial/ratchet/native leaf is recovered from the same canonical production cell; the entire original auxiliary and CTX state is preserved. -/
theorem query_source (source : FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (query : Leaf.Domain) (before : RawCtxSharedPrimitive.SharedState Auxiliary) :
    (simulateQ (RawCtxKdfRequestTable.directImpl source (leaf source writer)) (compile query)).run before =
      (leaf source writer query).run before := by
  rcases query with recordQuery | nativeQuery
  · cases recordQuery with
    | initialKdf request =>
      by_cases canonical : request.info = ratchet.INITIAL_RATCHET_INFO
      · rcases request with ⟨input, info⟩
        simp only at canonical
        subst info
        simp only [compile, ite_true, simulateQ_map, simulateQ_spec_query,
          RawCtxKdfRequestTable.directImpl, StateT.run_pure, map_pure,
          RawCtxKdfRequestTable.initialResponse_source, leaf, QueryImpl.add_apply_inl]
        rfl
      · simp only [compile, canonical, ite_false, simulateQ_spec_query, RawCtxKdfRequestTable.directImpl]
    | ratchetKdf request =>
      simp only [compile, simulateQ_map, simulateQ_spec_query, RawCtxKdfRequestTable.directImpl,
        StateT.run_pure, map_pure, RawCtxKdfRequestTable.fullResponse_source,
        leaf, QueryImpl.add_apply_inl]
      rfl
    | _ => simp only [compile, simulateQ_spec_query, RawCtxKdfRequestTable.directImpl]
  · cases nativeQuery with
    | inl request =>
      simp only [compile, simulateQ_map, simulateQ_spec_query, RawCtxKdfRequestTable.directImpl,
        StateT.run_pure, map_pure, RawCtxKdfRequestTable.fullResponse_source,
        leaf, QueryImpl.add_apply_inr]
      rfl
    | inr query => simp only [compile, simulateQ_spec_query, RawCtxKdfRequestTable.directImpl]

/-- Complete adaptive initial-record and ongoing native continuations retain the same actual result, auxiliary state and shared CTX cache under canonical full-cell reification. -/
theorem program_source (source : FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (work : OracleComp Leaf Value) (before : RawCtxSharedPrimitive.SharedState Auxiliary) :
    (simulateQ (RawCtxKdfRequestTable.directImpl source (leaf source writer)) (simulateQ compile work)).run before =
      (simulateQ (leaf source writer) work).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, query_source, ih]

/-- One actual-source memo table jointly covers all initial64 and ongoing76 requests through the entire adaptive program. Only private memoization is erased; every original primitive effect and shared CTX cache is retained. -/
theorem source_table (source : FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (work : OracleComp Leaf Value) (before : RawCtxSharedPrimitive.SharedState Auxiliary)
    (table : RawCtxKdfRequestTable.Table) (consistent : RawCtxKdfRequestTable.Consistent source table) :
    (simulateQ (leaf source writer) work).run before =
      (fun result => (result.1, result.2.1)) <$>
        (simulateQ (RawCtxKdfRequestTable.tableImpl source (leaf source writer)) (simulateQ compile work)).run (before, table) := by
  rw [← program_source source writer work before]
  exact RawCtxKdfRequestTable.table_complete source (leaf source writer) (simulateQ compile work) before table consistent

/-- Actual empty initialization derives the shared canonical source-table relation with no supplied hidden-table correspondence. -/
theorem cold_table (source : FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (work : OracleComp Leaf Value) (before : RawCtxSharedPrimitive.SharedState Auxiliary) :
    (simulateQ (leaf source writer) work).run before =
      (fun result => (result.1, result.2.1)) <$>
        (simulateQ (RawCtxKdfRequestTable.tableImpl source (leaf source writer)) (simulateQ compile work)).run (before, ∅) :=
  source_table source writer work before ∅ (RawCtxKdfRequestTable.consistent_empty source)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCells.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCells.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCells.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCells.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCells.source_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCells.source_table

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCells.cold_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCells.cold_table

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCells
