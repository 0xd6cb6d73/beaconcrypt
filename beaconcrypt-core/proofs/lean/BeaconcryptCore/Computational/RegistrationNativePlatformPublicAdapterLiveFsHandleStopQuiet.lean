-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellServiceStop
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
/-! Structural no-reveal certificates transport the tracker through an actual AST while retaining its entire returned value, including any reached native state. Only root and lineage disclosure constructors are excluded; ordinary coins and cell derivations remain available. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (track)

/-- Only actual cell disclosures may mark the tracker; derivations and all coins are quiet. -/
def NonReveal : (Spec + unifSpec).Domain → Prop
  | .inl (.reveal _ _) | .inl .revealRoot => False
  | _ => True

/-- A certified non-disclosure is outside every schedule's protected set. -/
theorem nonReveal_free (stop : Direction → Nat) (query : (Spec + unifSpec).Domain)
    (quiet : NonReveal query) : prot stop query = false := by
  rcases query with (_ | ⟨direction, depth⟩ | ⟨direction, depth⟩ | _) | query <;>
    simp_all [NonReveal, prot]

/-- Output mapping preserves a structural query certificate. -/
theorem quiet_map {A B : Type} (f : A → B) (work : OracleComp (Spec + unifSpec) A)
    (quiet : work.AllQueriesSatisfy NonReveal) : (f <$> work).AllQueriesSatisfy NonReveal :=
  (OracleComp.isQueryBound_map_iff work f () _ _).2 quiet

/-- A source AST restricted to allowed queries is quiet when each actual allowed handler is quiet. -/
theorem quiet_simulate {I : Type} {base : OracleSpec I} {A : Type}
    (handler : QueryImpl base (OracleComp (Spec + unifSpec))) (allowed : I → Prop)
    (steps : ∀ query, allowed query → (handler query).AllQueriesSatisfy NonReveal)
    (work : OracleComp base A) (safe : work.AllQueriesSatisfy allowed) :
    (simulateQ handler work).AllQueriesSatisfy NonReveal := by
  induction work using OracleComp.inductionOn with
  | pure value => simp
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at safe
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
    exact allQueriesSatisfy_bind (steps query safe.1) (fun reply => ih reply (safe.2 reply))

/-- The same source certificate retains the entire reached StateT state. -/
theorem quiet_simulate_run {I : Type} {base : OracleSpec I} {A State : Type}
    (handler : QueryImpl base (StateT State (OracleComp (Spec + unifSpec)))) (allowed : I → Prop)
    (steps : ∀ query, allowed query → ∀ state, ((handler query).run state).AllQueriesSatisfy NonReveal)
    (work : OracleComp base A) (safe : work.AllQueriesSatisfy allowed) (state : State) :
    ((simulateQ handler work).run state).AllQueriesSatisfy NonReveal := by
  induction work using OracleComp.inductionOn generalizing state with
  | pure value => simp
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at safe
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, StateT.run_bind]
    exact allQueriesSatisfy_bind (steps query safe.1 state) (fun reply => ih reply.1 (safe.2 reply.1) reply.2)

/-- Every AST satisfies the unrestricted source predicate. -/
theorem all_queries {I : Type} {base : OracleSpec I} {A : Type} (work : OracleComp base A) :
    work.AllQueriesSatisfy (fun _ => True) := by
  induction work using OracleComp.inductionOn with
  | pure value => simp
  | query_bind query next ih => exact ⟨trivial, ih⟩

/-- A quiet actual AST returns its complete value and leaves only the external tracker unchanged. -/
theorem track_quiet {A : Type} (stop : Direction → Nat)
    (handler : QueryImpl (Spec + unifSpec) ProbComp) (work : OracleComp (Spec + unifSpec) A)
    (quiet : work.AllQueriesSatisfy NonReveal) (before : Bool) :
    (simulateQ (track (prot stop) handler) work).run before =
      (fun result => (result, before)) <$> simulateQ handler work := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at quiet
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, track, StateT.run_mk, bind_map_left, nonReveal_free stop query quiet.1, Bool.or_false]
    simp only [map_bind, ih, quiet.2]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.NonReveal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.NonReveal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.nonReveal_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.nonReveal_free

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.quiet_map' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.quiet_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.quiet_simulate' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.quiet_simulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.quiet_simulate_run' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.quiet_simulate_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.all_queries' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.all_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.track_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.track_quiet
