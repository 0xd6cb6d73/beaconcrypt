-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer
/-! Exact reassociation of three actual stateful interpreters retains every state and response. It lets the completed client query invariant use the client/Word/tracker grouping while the final raw tracked work keeps the original handleClient output tuple. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply stack_run)
variable {IA IB IC : Type} {A : OracleSpec IA} {B : OracleSpec IB} {C : OracleSpec IC}
variable {SC SW SB Value : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
variable (client : QueryImpl A (StateT SC (OracleComp B)))
variable (word : QueryImpl B (StateT SW (OracleComp C))) (base : QueryImpl C (StateT SB m))

/-- One actual query has exactly the same result after product-state reassociation. -/
theorem stack_associate_query (query : A.Domain) (sc : SC) (sw : SW) (sb : SB) :
    (fun result => (result.1, (result.2.1.1, (result.2.1.2, result.2.2)))) <$>
      ((stack (stack client word) base query).run ((sc, sw), sb)) =
        (stack client (stack word base) query).run (sc, (sw, sb)) := by
  simp only [stack_apply, simulateQ_map, StateT.run_map, Functor.map_map]
  rw [stack_run]
  simp only [Functor.map_map]

/-- Every actual adaptive program retains all three reached states after the same reassociation. -/
theorem stack_associate_program (work : OracleComp A Value) (sc : SC) (sw : SW) (sb : SB) :
    (fun result => (result.1, (result.2.1.1, (result.2.1.2, result.2.2)))) <$>
      ((simulateQ (stack (stack client word) base) work).run ((sc, sw), sb)) =
        (simulateQ (stack client (stack word base)) work).run (sc, (sw, sb)) := by
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _
    (fun state => (state.1.1, (state.1.2, state.2)))
    (fun query state => stack_associate_query client word base query state.1.1 state.1.2 state.2)
    work ((sc, sw), sb)

/-- Raw tracking of the original stacked work is the exact inverse association of the grouped run. -/
theorem tracked_program_associate (work : OracleComp A Value) (sc : SC) (sw : SW) (sb : SB) :
    (simulateQ base ((simulateQ (stack client word) work).run (sc, sw))).run sb =
      (fun result => ((result.1, (result.2.1, result.2.2.1)), result.2.2.2)) <$>
        (simulateQ (stack client (stack word base)) work).run (sc, (sw, sb)) := by
  rw [stack_run (stack client word) base work (sc, sw) sb]
  rw [← stack_associate_program client word base work sc sw sb]
  simp only [Functor.map_map]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stack_associate_query' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stack_associate_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stack_associate_program' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stack_associate_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.tracked_program_associate' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.tracked_program_associate
