-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
/-! A stronger query certificate isolates callbacks that use only the original coin interpreter. The full returned native/provider/cache state remains part of each computation; this restriction asserts neither purity nor successful execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService

/-- Only original right-injected coins are permitted; every cell constructor is excluded. -/
def OnlyCoins : CellSpec.Domain → Prop
  | .inl _ => False
  | .inr _ => True

/-- Mapping a complete result adds no query. -/
theorem onlyCoins_map {A B : Type} (f : A → B) (work : OracleComp CellSpec A)
    (safe : work.AllQueriesSatisfy OnlyCoins) : (f <$> work).AllQueriesSatisfy OnlyCoins :=
  (OracleComp.isQueryBound_map_iff work f () _ _).2 safe

/-- All actual source queries may be interpreted when each actual handler is coin-only. -/
theorem onlyCoins_simulate {I : Type} {base : OracleSpec I} {A : Type}
    (handler : QueryImpl base (OracleComp CellSpec))
    (steps : ∀ query, (handler query).AllQueriesSatisfy OnlyCoins) (work : OracleComp base A) :
    (simulateQ handler work).AllQueriesSatisfy OnlyCoins := by
  induction work using OracleComp.inductionOn with
  | pure value => simp
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    exact allQueriesSatisfy_bind (steps query) ih

/-- Stateful interpretation retains the certificate on the full result and every reached state. -/
theorem onlyCoins_simulate_run {I : Type} {base : OracleSpec I} {A State : Type}
    (handler : QueryImpl base (StateT State (OracleComp CellSpec)))
    (steps : ∀ query state, ((handler query).run state).AllQueriesSatisfy OnlyCoins)
    (work : OracleComp base A) (state : State) :
    ((simulateQ handler work).run state).AllQueriesSatisfy OnlyCoins := by
  induction work using OracleComp.inductionOn generalizing state with
  | pure value => simp
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    exact allQueriesSatisfy_bind (steps query state) (fun reply => ih reply.1 reply.2)

/-- The actual source coin embedding has no left-injected cell query. -/
theorem coins_only {A : Type} (work : ProbComp A) :
    (simulateQ coins work).AllQueriesSatisfy OnlyCoins :=
  onlyCoins_simulate coins (fun query => by simp [coins, OnlyCoins]) work

/-- A coin-only AST has the same complete result under either cell interpreter and the same coin interpreter. -/
theorem onlyCoins_interpret {A : Type} (work : OracleComp CellSpec A)
    (safe : work.AllQueriesSatisfy OnlyCoins)
    (left right : QueryImpl CellService.Spec ProbComp) (other : QueryImpl unifSpec ProbComp) :
    simulateQ (left + other) work = simulateQ (right + other) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at safe
    cases query with
    | inl cell => exact False.elim safe.1
    | inr coin =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, QueryImpl.add_apply_inr]
      exact congrArg (fun continuation : unifSpec.Range coin → ProbComp A => other coin >>= continuation)
        (funext (fun reply => ih reply (safe.2 reply)))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.OnlyCoins' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.OnlyCoins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.onlyCoins_map' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.onlyCoins_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.onlyCoins_simulate' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.onlyCoins_simulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.onlyCoins_simulate_run' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.onlyCoins_simulate_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.coins_only' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.coins_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.onlyCoins_interpret' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.onlyCoins_interpret
