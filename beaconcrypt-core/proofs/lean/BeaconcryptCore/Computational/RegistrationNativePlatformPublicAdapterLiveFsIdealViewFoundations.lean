-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop
/-! The public record view retains the projected client, adversary value, publication and truncated world. Bad outcomes and failed startup have one failed view. Eligibility can use any representative of the projected client because the accepted all-state decision law proves independence from hidden fields. The actual flat result map factors through the masked joint projection. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsIdealSteps (clientView piR badR TauR badOut)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady (FlatState)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup (RecordResult)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)

/-- The actual optional record result together with its original outer escape bit. -/
abbrev RO (source : RegistrationNativeMldsa.Source) (KemSK Value : Type) := RecordResult source KemSK Value × Bool

/-- The complete kept client fields, including both mode-P transcripts and first/count without the private bit. -/
abbrev ClientR (source : RegistrationNativeMldsa.Source) (KemSK : Type) :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ViewType (clientView (source := source) (KemSK := KemSK))

/-- Publication, adversary value, projected client and world form the visible result; none is the fixed failed view. -/
abbrev ViewR (source : RegistrationNativeMldsa.Source) (KemSK Value : Type) :=
  Option (RegistrationNativeExperiment.Public × (Value × (ClientR source KemSK × CellService.World)))

variable {source : RegistrationNativeMldsa.Source} {KemSK Value : Type}

/-- Failed startup and bad outputs share one fixed public view. -/
def failedView : ViewR source KemSK Value := none

open Classical in
/-- A representative is chosen only from the actual projection fiber; unused non-image inputs use the original empty client. -/
noncomputable def restoreG (client : ClientR source KemSK) : StateG CellService.Handle source KemSK :=
  if image : ∃ state, clientView state = client then image.choose
  else RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH

/-- Every actual projected client is restored inside its own projection fiber. -/
theorem restore_view (state : StateG CellService.Handle source KemSK) :
    clientView (restoreG (clientView state)) = clientView state := by
  classical
  have image : ∃ current, clientView current = clientView state := ⟨state, rfl⟩
  simp only [restoreG, dite_eq_left image]
  exact image.choose_spec

open Classical in
/-- The actual final result is viewed without changing its execution; every bad result has the failed view. -/
noncomputable def viewR (result : RO source KemSK Value) : ViewR source KemSK Value :=
  if badOut result then failedView else
    result.1.map fun packet => (packet.1.1, (packet.1.2.1, (clientView packet.1.2.2, packet.2)))

/-- Badness maps the actual result to the fixed failed view. -/
theorem view_bad (result : RO source KemSK Value) (bad : badOut result) : viewR result = failedView := by
  classical
  simp only [viewR, bad, ite_true]

/-- The None startup packet has the failed view for either escape coordinate. -/
theorem view_none (escape : Bool) : viewR (none, escape) = (failedView : ViewR source KemSK Value) := by
  classical
  have clear : ¬badOut ((none, escape) : RO source KemSK Value) := by
    intro impossible
    exact impossible
  rw [viewR, ite_eq_right clear]
  rfl

/-- This is exactly the original slotRun final map after Ready.project, with its same reached client and escape. -/
def postR {n : Nat} {P : Type} (direction : Direction) (position : Nat)
    (publication : RegistrationNativeExperiment.Public) (world : CellService.World)
    (result : Value × FlatState n source P KemSK) : RO source KemSK Value :=
  (some ((publication, (result.1, result.2.1.1)),
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate direction position world), result.2.2)

/-- The actual result view can be read from the masked joint projection at the fixed publication and world. -/
def viewM {n : Nat} {P : Type} (direction : Direction) (position : Nat)
    (publication : RegistrationNativeExperiment.Public) (world : CellService.World) :
    Option (Value × TauR n source P KemSK) → ViewR source KemSK Value
  | none => failedView
  | some (value, tau) => some (publication, (value, (tau.1,
      RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate direction position world)))

/-- The fixed failed projected outcome has the failed view. -/
theorem viewM_none {n : Nat} {P : Type} (direction : Direction) (position : Nat)
    (publication : RegistrationNativeExperiment.Public) (world : CellService.World) :
    viewM (n := n) (source := source) (P := P) (KemSK := KemSK) (Value := Value) direction position publication world none = failedView := rfl

/-- On the original final result map, badness is exactly the same projected predicate. -/
theorem post_bad {n : Nat} {P : Type} (direction : Direction) (position : Nat)
    (publication : RegistrationNativeExperiment.Public) (world : CellService.World)
    (result : Value × FlatState n source P KemSK) :
    badOut (postR direction position publication world result) ↔ badR (piR direction position result.2) :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.bad_result_factors direction position result

/-- The full literal post-map factors through the masked projection, even before restricting to supported executions. -/
theorem view_factor {n : Nat} {P : Type} (direction : Direction) (position : Nat)
    (_hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (publication : RegistrationNativeExperiment.Public) (world : CellService.World)
    (result : Value × FlatState n source P KemSK) :
    viewR (postR direction position publication world result) =
      viewM direction position publication world (maskOut badR (Prod.map id (piR direction position) result)) := by
  classical
  change viewR (postR direction position publication world result) =
    viewM direction position publication world (if badR (piR direction position result.2) then none else some (result.1, piR direction position result.2))
  by_cases bad : badR (piR direction position result.2)
  · rw [ite_eq_left bad, view_bad _ ((post_bad direction position publication world result).mpr bad)]
    rfl
  · have good : ¬badOut (postR direction position publication world result) := by
      intro outBad
      exact bad ((post_bad direction position publication world result).mp outBad)
    rw [ite_eq_right bad, viewR, ite_eq_right good]
    rfl

variable {budget : PqxdhDeploymentInterface.Budget}
variable (fixed : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
variable (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
variable (target : Session budget) (index : Fin (budget.accept + budget.finish))
variable (direction : Direction) (position : Nat)

/-- The complete winning-disabled decision, including every byte-exclusion gate, depends only on the kept client fields. -/
theorem ctx_decision_view (publication : RegistrationNativeExperiment.Public) (value : Value)
    (left right : StateG CellService.Handle source KemSK) (same : clientView left = clientView right)
    (world : CellService.World) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision fixed budget filter guess target index direction position false
        (some ((publication, (value, left)), world)) =
      RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision fixed budget filter guess target index direction position false
        (some ((publication, (value, right)), world)) := by
  obtain ⟨_, okay, selected, spans, candidates⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_client_view fixed.crypto budget filter guess target value left right same
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision,
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.decisionOf,
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.event,
    RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event,
    okay, selected, spans, candidates]

/-- Choosing a representative does not change any original eligibility or byte-exclusion decision. -/
theorem restore_decision (publication : RegistrationNativeExperiment.Public) (value : Value)
    (state : StateG CellService.Handle source KemSK) (world : CellService.World) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision fixed budget filter guess target index direction position false
        (some ((publication, (value, restoreG (clientView state))), world)) =
      RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision fixed budget filter guess target index direction position false
        (some ((publication, (value, state)), world)) :=
  ctx_decision_view fixed filter guess target index direction position publication value _ state (restore_view state) world

/-- Eligibility is evaluated from the public view with winning disabled; the failed view is false. -/
noncomputable def eligR : ViewR source KemSK Value → Bool
  | none => false
  | some (publication, (value, (client, world))) =>
      RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision fixed budget filter guess target index direction position false
        (some ((publication, (value, restoreG client)), world))

/-- The guess reads only the adversary value; the failed view guesses false. -/
def guessR : ViewR source KemSK Value → Bool
  | none => false
  | some (_, (value, _)) => guess value

/-- The fixed failed view is never eligible. -/
theorem failed_elig : eligR fixed filter guess target index direction position (failedView : ViewR source KemSK Value) = false := rfl

/-- On every good result, the original eligibility decision is exactly eligibility of its public view. -/
theorem elig_good (result : RO source KemSK Value) (good : ¬badOut result) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision fixed budget filter guess target index direction position false result.1 =
      eligR fixed filter guess target index direction position (viewR result) := by
  classical
  rw [viewR, ite_eq_right good]
  cases optional : result.1 with
  | none => rfl
  | some packet =>
      dsimp only [Option.map_some, eligR]
      exact (restore_decision fixed filter guess target index direction position packet.1.1 packet.1.2.1 packet.1.2.2 packet.2).symm

/-- The original world-side byte gate has the same unconditional stored-bit factor as the pure record decision. -/
theorem ctx_winning_factor (winning : Bool) (publication : RegistrationNativeExperiment.Public) (value : Value)
    (state : StateG CellService.Handle source KemSK) (world : CellService.World) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision fixed budget filter guess target index direction position winning
        (some ((publication, (value, state)), world)) =
      (RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision fixed budget filter guess target index direction position false
          (some ((publication, (value, state)), world)) &&
        decide (winning = true → state.ledger.ledger.test.map PqxdhDeploymentSecrecy.TestState.bit = some (guess value))) := by
  classical
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision,
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.decisionOf,
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.event,
    RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event]
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_winning_factor fixed.crypto budget filter guess target winning]
  simp only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

/-- Eligibility forces the original stored test to be present; this is a pure event fact, without a run assumption. -/
theorem eligible_tested (result : RO source KemSK Value)
    (accepted : RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision fixed budget filter guess target index direction position false result.1 = true) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.testBit result ≠ none := by
  have eligible := RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_eligible fixed budget filter guess target index direction position false result.1 accepted
  cases optional : result.1 with
  | none =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.eligibleResult, optional, Bool.false_eq_true] at eligible
  | some packet =>
      have okay : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.ok fixed.crypto budget filter guess target false packet.1.2 = true := by
        exact (Bool.and_eq_true_iff.mp (by simpa only [RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.eligibleResult, optional] using eligible)).1
      have one := RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_ok_count fixed.crypto budget filter guess target false packet.1.2 okay
      cases phase : packet.1.2.2.ledger.ledger.test with
      | none =>
          simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.testCount, phase, Option.map_none, Option.getD_none, Nat.zero_ne_one] at one
      | some stored =>
          simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.testBit, optional, Option.bind_some, phase, Option.map_some]
          intro impossible
          cases impossible

/-- On good results, the original decisions split once the stored-bit fact is supplied; actual run support will discharge that fact internally. -/
theorem split_good (bit : Bool) (result : RO source KemSK Value) (good : ¬badOut result)
    (stored : RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.testBit result ≠ none →
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.testBit result = some bit) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision fixed budget filter guess target index direction position false result.1 =
        eligR fixed filter guess target index direction position (viewR result) ∧
      RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision fixed budget filter guess target index direction position true result.1 =
        (eligR fixed filter guess target index direction position (viewR result) && decide (guessR guess (viewR result) = bit)) := by
  classical
  have eligibility := elig_good fixed filter guess target index direction position result good
  refine ⟨eligibility, ?_⟩
  rw [← eligibility, viewR, ite_eq_right good]
  cases optional : result.1 with
  | none => rfl
  | some packet =>
      dsimp only [Option.map_some, guessR]
      rw [ctx_winning_factor fixed filter guess target index direction position true]
      by_cases admitted : RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision fixed budget filter guess target index direction position false (some packet) = true
      · have accepted : RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision fixed budget filter guess target index direction position false result.1 = true := by
          rw [optional]
          exact admitted
        have testBit := stored (eligible_tested fixed filter guess target index direction position result accepted)
        have sameBit : packet.1.2.2.ledger.ledger.test.map PqxdhDeploymentSecrecy.TestState.bit = some bit := by
          simpa only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.testBit, optional, Option.bind_some] using testBit
        rw [admitted]
        simp [sameBit, eq_comm]
      · have rejected := Bool.eq_false_iff.mpr admitted
        rw [rejected]
        rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.RO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.RO

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ClientR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ClientR

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ViewR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ViewR

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.failedView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.failedView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.restoreG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.restoreG

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.restore_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.restore_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.viewR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.viewR
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.viewR includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.clientView]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.view_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.view_bad

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.view_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.view_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.postR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.postR
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.postR includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.viewM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.viewM
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.viewM includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.viewM_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.viewM_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.post_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.post_bad
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.post_bad includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.bad_result_factors]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.view_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.view_factor
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.view_factor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.post_bad,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.view_bad]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ctx_decision_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ctx_decision_view
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ctx_decision_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_client_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.restore_decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.restore_decision
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.restore_decision includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ctx_decision_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.restore_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.eligR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.eligR
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.eligR includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.restoreG]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.guessR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.guessR

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.failed_elig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.failed_elig

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.elig_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.elig_good
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.elig_good includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.restore_decision]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ctx_winning_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ctx_winning_factor
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ctx_winning_factor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_winning_factor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.eligible_tested' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.eligible_tested
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.eligible_tested includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_ok_count,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_eligible]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.split_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.split_good
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.split_good includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.elig_good,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ctx_winning_factor,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.eligible_tested]
