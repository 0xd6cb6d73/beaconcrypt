-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietBranches
/-! Nested frontend, environment, primitive and observation states are retained through structural certificate transport. These helpers expose the exact two- and three-StateT tuple associations and constrain only queries of the actual source AST. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (CellSpec)

/-- Two-layer sequencing passes both actual reached states to its continuation. -/
theorem state_bind_quiet2 {Outer Inner A B : Type}
    (first : StateT Outer (StateT Inner (OracleComp CellSpec)) A)
    (next : A → StateT Outer (StateT Inner (OracleComp CellSpec)) B)
    (head : ∀ outer inner, ((first.run outer).run inner).AllQueriesSatisfy NonReveal)
    (tail : ∀ reply outer inner, (((next reply).run outer).run inner).AllQueriesSatisfy NonReveal)
    (outer : Outer) (inner : Inner) :
    (((first >>= next).run outer).run inner).AllQueriesSatisfy NonReveal :=
  allQueriesSatisfy_bind (head outer inner) (fun reply => tail reply.1.1 reply.1.2 reply.2)

/-- Lifting one stateful body adds only the unchanged outer state. -/
theorem state_lift_quiet2 {Outer Inner A : Type} (work : StateT Inner (OracleComp CellSpec) A)
    (quiet : ∀ inner, (work.run inner).AllQueriesSatisfy NonReveal) (outer : Outer) (inner : Inner) :
    (((StateT.lift work : StateT Outer (StateT Inner (OracleComp CellSpec)) A).run outer).run inner).AllQueriesSatisfy NonReveal :=
  allQueriesSatisfy_bind (quiet inner) (fun _ => allQueriesSatisfy_pure _ _)

/-- Three-layer sequencing retains the exact owner/environment/persistent-state association. -/
theorem state_bind_quiet3 {Outer Middle Inner A B : Type}
    (first : StateT Outer (StateT Middle (StateT Inner (OracleComp CellSpec))) A)
    (next : A → StateT Outer (StateT Middle (StateT Inner (OracleComp CellSpec))) B)
    (head : ∀ outer middle inner, (((first.run outer).run middle).run inner).AllQueriesSatisfy NonReveal)
    (tail : ∀ reply outer middle inner, ((((next reply).run outer).run middle).run inner).AllQueriesSatisfy NonReveal)
    (outer : Outer) (middle : Middle) (inner : Inner) :
    ((((first >>= next).run outer).run middle).run inner).AllQueriesSatisfy NonReveal :=
  allQueriesSatisfy_bind (head outer middle inner) (fun reply => tail reply.1.1.1 reply.1.1.2 reply.1.2 reply.2)

/-- Lifting a two-layer body adds only the unchanged outer state. -/
theorem state_lift_quiet3 {Outer Middle Inner A : Type}
    (work : StateT Middle (StateT Inner (OracleComp CellSpec)) A)
    (quiet : ∀ middle inner, ((work.run middle).run inner).AllQueriesSatisfy NonReveal)
    (outer : Outer) (middle : Middle) (inner : Inner) :
    ((((StateT.lift work : StateT Outer (StateT Middle (StateT Inner (OracleComp CellSpec))) A).run outer).run middle).run inner).AllQueriesSatisfy NonReveal :=
  allQueriesSatisfy_bind (quiet middle inner) (fun _ => allQueriesSatisfy_pure _ _)

/-- Actual allowed-query simulation preserves the complete two-layer result. -/
theorem quiet_simulate_run2 {I : Type} {base : OracleSpec I} {A Outer Inner : Type}
    (handler : QueryImpl base (StateT Outer (StateT Inner (OracleComp CellSpec)))) (allowed : I → Prop)
    (steps : ∀ query, allowed query → ∀ outer inner, (((handler query).run outer).run inner).AllQueriesSatisfy NonReveal)
    (work : OracleComp base A) (safe : work.AllQueriesSatisfy allowed) (outer : Outer) (inner : Inner) :
    (((simulateQ handler work).run outer).run inner).AllQueriesSatisfy NonReveal := by
  induction work using OracleComp.inductionOn generalizing outer inner with
  | pure value => simp
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at safe
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, StateT.run_bind]
    exact allQueriesSatisfy_bind (steps query safe.1 outer inner)
      (fun reply => ih reply.1.1 (safe.2 reply.1.1) reply.1.2 reply.2)

/-- Actual allowed-query simulation preserves the complete three-layer result. -/
theorem quiet_simulate_run3 {I : Type} {base : OracleSpec I} {A Outer Middle Inner : Type}
    (handler : QueryImpl base (StateT Outer (StateT Middle (StateT Inner (OracleComp CellSpec))))) (allowed : I → Prop)
    (steps : ∀ query, allowed query → ∀ outer middle inner,
      ((((handler query).run outer).run middle).run inner).AllQueriesSatisfy NonReveal)
    (work : OracleComp base A) (safe : work.AllQueriesSatisfy allowed)
    (outer : Outer) (middle : Middle) (inner : Inner) :
    ((((simulateQ handler work).run outer).run middle).run inner).AllQueriesSatisfy NonReveal := by
  induction work using OracleComp.inductionOn generalizing outer middle inner with
  | pure value => simp
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at safe
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, StateT.run_bind]
    exact allQueriesSatisfy_bind (steps query safe.1 outer middle inner)
      (fun reply => ih reply.1.1.1 (safe.2 reply.1.1.1) reply.1.1.2 reply.1.2 reply.2)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.state_bind_quiet2' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.state_bind_quiet2

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.state_lift_quiet2' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.state_lift_quiet2

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.state_bind_quiet3' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.state_bind_quiet3

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.state_lift_quiet3' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.state_lift_quiet3

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.quiet_simulate_run2' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.quiet_simulate_run2

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.quiet_simulate_run3' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.quiet_simulate_run3
