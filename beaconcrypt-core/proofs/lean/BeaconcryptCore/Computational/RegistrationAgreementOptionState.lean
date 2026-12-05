-- SPDX-License-Identifier: 0BSD
import VCVio.OracleComp.SimSemantics.StateT.Basic
/-! An arbitrary stateful component interpretation commutes with an adaptive optional client while retaining both complete state coordinates. An outer optional stop preserves its actual reached local and component state. No source correspondence, losslessness or nonstopping premise is supplied. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationAgreementOptionState
variable {I J S T A : Type} {user : OracleSpec I} {component : OracleSpec J}
variable {m : Type → Type} [Monad m] [LawfulMonad m]

def lower (outer : QueryImpl component (StateT T m))
    (inner : QueryImpl user (OptionT (StateT S (OracleComp component)))) :
    QueryImpl user (OptionT (StateT (S × T) m)) := fun query => OptionT.mk fun before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ outer ((inner query).run.run before.1)).run before.2

omit [LawfulMonad m] in
/-- A literal lower leaf retains the exact optional reply and both complete reached states. -/
theorem query (outer : QueryImpl component (StateT T m))
    (inner : QueryImpl user (OptionT (StateT S (OracleComp component))))
    (request : user.Domain) (localState : S) (componentState : T) :
    ((lower outer inner request).run).run (localState, componentState) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ outer ((inner request).run.run localState)).run componentState := rfl

/-- The complete adaptive optional client commutes with the literal stateful component source, including all stopping states. -/
theorem program (outer : QueryImpl component (StateT T m))
    (inner : QueryImpl user (OptionT (StateT S (OracleComp component))))
    (work : OracleComp user A) (localState : S) (componentState : T) :
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ outer (((simulateQ inner work).run).run localState)).run componentState =
      ((simulateQ (lower outer inner) work).run).run (localState, componentState) := by
  induction work using OracleComp.inductionOn generalizing localState componentState with
  | pure value =>
    simp only [simulateQ_pure, OptionT.run_pure, StateT.run_pure, map_pure]
  | query_bind request next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, OptionT.run_bind, Option.elimM,
      StateT.run_bind, map_bind, lower, OptionT.run_mk]
    change _ = (
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ outer ((inner request).run.run localState)).run componentState) >>= _
    rw [bind_map_left]
    apply bind_congr
    rintro ⟨⟨answer, afterLocal⟩, afterComponent⟩
    cases answer with
    | none => simp only [Option.elim_none, StateT.run_pure, simulateQ_pure, map_pure]
    | some value =>
      simp only [Option.elim_some]
      exact ih value afterLocal afterComponent

end BeaconcryptCore.Computational.RegistrationAgreementOptionState

/-- info: 'BeaconcryptCore.Computational.RegistrationAgreementOptionState.query' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAgreementOptionState.query

/-- info: 'BeaconcryptCore.Computational.RegistrationAgreementOptionState.program' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAgreementOptionState.program
