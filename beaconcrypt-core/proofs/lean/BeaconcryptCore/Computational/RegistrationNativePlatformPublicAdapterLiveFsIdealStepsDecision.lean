-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealStepsAbsorb
/-! World-free record eligibility depends only on the kept client fields and public transcript views. The hidden winning bit is exposed by an exact factorization on every state, without a support or bit-correctness premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Value Root : Type}

/-- The public gate separates eligibility from its exact original winning-bit condition. -/
theorem public_gate_winning_factor (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (target : Session budget)
    (winning : Bool) (value : Value × RegistrationNativeLedger.State)
    (history : RegistrationNativePlatformPublicAdapterLiveDisclosure.History source KemSK)
    (selected : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.Selection budget Root) :
    publicGate budget filter guess target winning value history selected =
      (publicGate budget filter guess target false value history selected &&
        decide (winning = true → value.2.ledger.test.map PqxdhDeploymentSecrecy.TestState.bit = some (guess value.1))) := by
  classical
  simp only [publicGate, Bool.false_eq_true, false_implies, and_true, Bool.decide_and, Bool.and_assoc]

/-- The actual pure record decision retains precisely the same winning-bit factor, even when no snapshot is selected. -/
theorem record_winning_factor (crypto : Pqxdh.Crypto) (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (target : Session budget)
    (winning : Bool) (point : Value × StateG CellService.Handle source KemSK) :
    RecordEvent.ok crypto budget filter guess target winning point =
      (RecordEvent.ok crypto budget filter guess target false point &&
        decide (winning = true → point.2.ledger.ledger.test.map PqxdhDeploymentSecrecy.TestState.bit = some (guess point.1))) := by
  unfold RecordEvent.ok
  cases chosen : selectionH crypto budget (point.1, point.2.ledger) point.2 with
  | none => exact (Bool.false_and _).symm
  | some selected =>
      dsimp only
      rw [public_gate_winning_factor budget filter guess target winning]
      simp only [Bool.and_assoc, Bool.and_comm]

/-- The original HPoint decision has the same unconditional exact factorization; its backend coordinate is unused. -/
theorem decision_factor (crypto : Pqxdh.Crypto) (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) (point : HPoint n source P KemSK Value) :
    okAt crypto budget filter guess target index winning point =
      (okAt crypto budget filter guess target index false point &&
        decide (winning = true → point.2.1.ledger.ledger.test.map PqxdhDeploymentSecrecy.TestState.bit = some (guess point.1))) :=
  record_winning_factor crypto budget filter guess target winning (point.1, point.2.1)


/-- An accepted original public gate retains its exact single-test condition. -/
theorem public_gate_single (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (target : Session budget)
    (winning : Bool) (value : Value × RegistrationNativeLedger.State)
    (history : RegistrationNativePlatformPublicAdapterLiveDisclosure.History source KemSK)
    (selected : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.Selection budget Root)
    (accepted : publicGate budget filter guess target winning value history selected = true) :
    RegistrationNativePlatformPublicAdapterLiveFsEvents.SingleTest value.2 :=
  (of_decide_eq_true accepted).2.1

/-- The actual pure record decision retains count one, for both winning flags and every state. -/
theorem record_ok_count (crypto : Pqxdh.Crypto) (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (target : Session budget)
    (winning : Bool) (point : Value × StateG CellService.Handle source KemSK)
    (accepted : RecordEvent.ok crypto budget filter guess target winning point = true) : testCount point.2.ledger.ledger = 1 := by
  unfold RecordEvent.ok at accepted
  cases chosen : selectionH crypto budget (point.1, point.2.ledger) point.2 with
  | none => simp only [chosen, Bool.false_eq_true] at accepted
  | some selected =>
      rw [chosen] at accepted
      have gate := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).1
      have single := public_gate_single budget filter guess target winning (point.1, point.2.ledger) point.2.history selected gate
      change point.2.ledger.ledger.test.map PqxdhDeploymentSecrecy.TestState.count = some 1 at single
      simp only [testCount, single, Option.getD_some]

/-- A stop or second attempted test makes the exact pure record decision false without a support premise. -/
theorem record_bad_reject (crypto : Pqxdh.Crypto) (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (target : Session budget)
    (winning : Bool) (point : Value × StateG CellService.Handle source KemSK)
    (bad : point.2.flag = true ∨ 2 ≤ testCount point.2.ledger.ledger) :
    RecordEvent.ok crypto budget filter guess target winning point = false := by
  apply Bool.of_not_eq_true
  intro accepted
  rcases bad with flagged | counted
  · have clear := RecordEvent.clear crypto budget filter guess target winning point accepted
    rw [flagged] at clear
    cases clear
  · have one := record_ok_count crypto budget filter guess target winning point accepted
    omega


/-- The final flat client result retains every coordinate used by badness, without requiring the discarded Word state. -/
def badResult (result : (Value × StateG CellService.Handle source KemSK) × Bool) : Prop :=
  result.1.2.flag = true ∨ result.2 = true ∨ 2 ≤ testCount result.1.2.ledger.ledger

/-- The actual public result and escape bit determine badness; startup failure contributes no successful decision. -/
def badOut (result : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.RecordResult source KemSK Value × Bool) : Prop :=
  match result.1 with
  | none => False
  | some packet => badResult (packet.1.2, result.2)

/-- Badness is exactly retained by the actual flat final client/escape projection. -/
theorem bad_result_factors (direction : Direction) (position : Nat)
    (result : Value × RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState n source P KemSK) :
    badResult ((result.1, result.2.1.1), result.2.2) ↔ badR (piR direction position result.2) := by
  exact (bad_factors direction position result.2).symm


/-- The complete original byte-exclusion event implies its exact eligible selected-position conjunct. -/
theorem decision_eligible (fixed : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value)
    (guess : Value → Bool) (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (direction : Direction) (position : Nat) (winning : Bool)
    (result : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.RecordResult source KemSK Value)
    (accepted : RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision fixed budget filter guess target index direction position winning result = true) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.eligibleResult fixed.crypto budget filter guess target direction position winning result = true := by
  cases result with
  | none => cases accepted
  | some packet =>
      change ((RecordEvent.ok fixed.crypto budget filter guess target winning packet.1.2 &&
        decide (RecordEvent.position fixed.crypto budget packet.1.2 = some (direction, position))) && _) = true at accepted
      exact (Bool.and_eq_true_iff.mp accepted).1

/-- A bad output accepted by the exact complete event must have its outer escape bit set; stop and counter badness are rejected by the original gate. -/
theorem decision_bad_escape (fixed : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value)
    (guess : Value → Bool) (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (direction : Direction) (position : Nat) (winning : Bool)
    (result : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.RecordResult source KemSK Value × Bool)
    (bad : badOut result)
    (accepted : RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision fixed budget filter guess target index direction position winning result.1 = true) :
    result.2 = true := by
  have eligible := decision_eligible fixed budget filter guess target index direction position winning result.1 accepted
  cases returned : result.1 with
  | none => simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.eligibleResult, returned, Bool.false_eq_true] at eligible
  | some packet =>
      have gate : RecordEvent.ok fixed.crypto budget filter guess target winning packet.1.2 = true := by
        have both : (RecordEvent.ok fixed.crypto budget filter guess target winning packet.1.2 &&
          decide (RecordEvent.position fixed.crypto budget packet.1.2 = some (direction, position))) = true := by
          simpa only [RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.eligibleResult, returned] using eligible
        exact (Bool.and_eq_true_iff.mp both).1
      rw [badOut, returned] at bad
      rcases bad with flagged | escaped | counted
      · have rejected := record_bad_reject fixed.crypto budget filter guess target winning packet.1.2 (Or.inl flagged)
        rw [gate] at rejected
        cases rejected
      · exact escaped
      · have rejected := record_bad_reject fixed.crypto budget filter guess target winning packet.1.2 (Or.inr counted)
        rw [gate] at rejected
        cases rejected


/-- Public registration lookups and their accept-attempt bound ignore only the raw plaintexts hidden by mode P. -/
theorem transcript_routing_view (left right : List PqxdhDeploymentInterface.Entry)
    (same : PqxdhDeploymentTranscript.SameView left right) :
    PqxdhDeploymentTranscript.acceptOf left = PqxdhDeploymentTranscript.acceptOf right ∧
      PqxdhDeploymentTranscript.buildOf left = PqxdhDeploymentTranscript.buildOf right ∧
      PqxdhDeploymentTranscript.finishOf left = PqxdhDeploymentTranscript.finishOf right ∧
      PqxdhDeploymentTranscript.acceptCount left = PqxdhDeploymentTranscript.acceptCount right := by
  have accepts : PqxdhDeploymentTranscript.acceptOf left = PqxdhDeploymentTranscript.acceptOf right := funext fun _ =>
    PqxdhDeploymentTranscript.findSome_view _ (PqxdhDeploymentTranscript.view_respects _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)) left right same
  have builds : PqxdhDeploymentTranscript.buildOf left = PqxdhDeploymentTranscript.buildOf right := funext fun _ =>
    PqxdhDeploymentTranscript.findSome_view _ (PqxdhDeploymentTranscript.view_respects _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)) left right same
  have finishes : PqxdhDeploymentTranscript.finishOf left = PqxdhDeploymentTranscript.finishOf right := funext fun _ =>
    PqxdhDeploymentTranscript.findSome_view _ (PqxdhDeploymentTranscript.view_respects _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)) left right same
  have counted : ∀ first second : List PqxdhDeploymentInterface.Entry,
      first.map PqxdhDeploymentInterface.Entry.query = second.map PqxdhDeploymentInterface.Entry.query →
        PqxdhDeploymentTranscript.acceptCount first = PqxdhDeploymentTranscript.acceptCount second := by
    intro first
    induction first with
    | nil =>
        intro second queries
        cases second with
        | nil => rfl
        | cons _ _ => simp at queries
    | cons entry rest ih =>
        intro second queries
        cases second with
        | nil => simp at queries
        | cons other rest' =>
            simp only [List.map_cons, List.cons.injEq] at queries
            have tail := ih rest' queries.2
            simp only [PqxdhDeploymentTranscript.acceptCount, List.countP_cons] at tail ⊢
            rw [queries.1, tail]
  refine ⟨accepts, builds, finishes, counted left right ?_⟩
  have mapped := congrArg (List.map PqxdhDeploymentInterface.PublicEntry.query) same
  simpa only [PqxdhDeploymentTranscript.SameView, List.map_map, Function.comp_def, PqxdhDeploymentInterface.Entry.view] using mapped

/-- The selected Beacon's registration session is computed entirely from the public transcript view. -/
theorem owner_session_view (wire : RegistrationNativeWire.Wire)
    (left right : List PqxdhDeploymentInterface.Entry) (same : PqxdhDeploymentTranscript.SameView left right)
    (index : Nat) :
    RegistrationNativePlatformPublicAdapterLiveFsWitness.ownerSession wire left index =
      RegistrationNativePlatformPublicAdapterLiveFsWitness.ownerSession wire right index := by
  have routes := transcript_routing_view left right same
  simp only [RegistrationNativePlatformPublicAdapterLiveFsWitness.ownerSession, routes.2.2.1, routes.2.1, routes.2.2.2]

/-- Public witness linkage is unchanged by mode-P-hidden raw receive bytes. -/
theorem public_link_view (crypto : Pqxdh.Crypto)
    (left right : List PqxdhDeploymentInterface.Entry) (same : PqxdhDeploymentTranscript.SameView left right)
    (scope : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (origin : Option (RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.Kind × Root × Option Nat))
    (roster : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.Roster) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.link crypto left scope origin roster =
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.link crypto right scope origin roster := by
  have accepts := (transcript_routing_view left right same).1
  have keys : RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)) left =
      RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)) right := by
    funext session
    simp only [RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey, accepts]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.link,
    RegistrationNativePlatformPublicAdapterLiveFsWitness.link,
    RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_view _ _ left right same,
    owner_session_view _ left right same, keys]

/-- Each retained snapshot's actual public view respects the mode-P transcript. -/
theorem snapshot_view (crypto : Pqxdh.Crypto)
    (left right : List PqxdhDeploymentInterface.Entry) (same : PqxdhDeploymentTranscript.SameView left right)
    (snapshot : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.Snapshot Root) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.asView crypto left snapshot =
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.asView crypto right snapshot := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.asView,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.view, public_link_view crypto left right same]

/-- The kept test coordinates preserve both first handle and attempted-test count while erasing its bit. -/
theorem client_test_fields (left right : StateG CellService.Handle source KemSK)
    (same : clientView left = clientView right) :
    left.ledger.ledger.test.map PqxdhDeploymentSecrecy.TestState.first = right.ledger.ledger.test.map PqxdhDeploymentSecrecy.TestState.first ∧
      left.ledger.ledger.test.map PqxdhDeploymentSecrecy.TestState.count = right.ledger.ledger.test.map PqxdhDeploymentSecrecy.TestState.count := by
  have tests := (client_fields left right same).2.1
  constructor
  · simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map Prod.fst) tests
  · simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map Prod.snd) tests

/-- The exact head selection is a function of the bit-erasing client projection on every state. -/
theorem selection_view (crypto : Pqxdh.Crypto) (budget : PqxdhDeploymentInterface.Budget)
    (value : Value) (left right : StateG CellService.Handle source KemSK)
    (same : clientView left = clientView right) :
    selectionH crypto budget (value, left.ledger) left = selectionH crypto budget (value, right.ledger) right := by
  have fields := client_fields left right same
  have tests := (client_test_fields left right same).1
  have snapshots := fields.2.2.2.2.2.2.1
  unfold selectionH
  rw [snapshots]
  congr 1
  funext snapshot
  rw [snapshot_view crypto left.ledger.ledger.transcript right.ledger.ledger.transcript fields.2.2.2.1]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.select, tests]


/-- Winning-free eligibility uses precisely the kept native view, count, history and public selected witness. -/
theorem public_gate_view (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (target : Session budget)
    (value : Value) (left right : StateG CellService.Handle source KemSK)
    (same : clientView left = clientView right)
    (selected : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.Selection budget CellService.Handle) :
    publicGate budget filter guess target false (value, left.ledger) left.history selected =
      publicGate budget filter guess target false (value, right.ledger) right.history selected := by
  obtain ⟨_, _, native, _, _, _, _, history⟩ := client_fields left right same
  have counts := (client_test_fields left right same).2
  simp only [publicGate, Bool.false_eq_true, false_implies, and_true,
    RegistrationNativePlatformPublicAdapterLiveFsEvents.SingleTest, native, history, counts]

/-- Every world-free pure record selector, including eligibility with winning disabled, factors through the actual bit-erasing client projection. -/
theorem decision_client_view (crypto : Pqxdh.Crypto) (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (target : Session budget)
    (value : Value) (left right : StateG CellService.Handle source KemSK)
    (same : clientView left = clientView right) :
    selectionH crypto budget (value, left.ledger) left = selectionH crypto budget (value, right.ledger) right ∧
      RecordEvent.ok crypto budget filter guess target false (value, left) = RecordEvent.ok crypto budget filter guess target false (value, right) ∧
      RecordEvent.position crypto budget (value, left) = RecordEvent.position crypto budget (value, right) ∧
      (∀ direction, RecordEvent.span crypto budget direction (value, left) = RecordEvent.span crypto budget direction (value, right)) ∧
      RecordEvent.candidates (value, left) = RecordEvent.candidates (value, right) := by
  have selected := selection_view crypto budget value left right same
  have fields := client_fields left right same
  refine ⟨selected, ?_, ?_, ?_, ?_⟩
  · simp only [RecordEvent.ok, selected, public_gate_view budget filter guess target value left right same, fields.1]
  · simp only [RecordEvent.position, selected]
  · intro direction
    simp only [RecordEvent.span, selected]
  · simp only [RecordEvent.candidates, RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.client_candidates,
      fields.2.2.2.2.2.2.2]

/-- At every selected site, piR-equal full states retain selection, eligibility, position, span and candidates; no support or bit-correctness premise occurs. -/
theorem decision_view (crypto : Pqxdh.Crypto) (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (target : Session budget)
    (direction : Direction) (position : Nat) (value : Value)
    (left right : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState n source P KemSK)
    (same : piR direction position left = piR direction position right) :
    selectionH crypto budget (value, left.1.1.ledger) left.1.1 = selectionH crypto budget (value, right.1.1.ledger) right.1.1 ∧
      RecordEvent.ok crypto budget filter guess target false (value, left.1.1) = RecordEvent.ok crypto budget filter guess target false (value, right.1.1) ∧
      RecordEvent.position crypto budget (value, left.1.1) = RecordEvent.position crypto budget (value, right.1.1) ∧
      (∀ selectedDirection, RecordEvent.span crypto budget selectedDirection (value, left.1.1) = RecordEvent.span crypto budget selectedDirection (value, right.1.1)) ∧
      RecordEvent.candidates (value, left.1.1) = RecordEvent.candidates (value, right.1.1) :=
  decision_client_view crypto budget filter guess target value left.1.1 right.1.1 (piR_fields direction position left right same).1


/-- The original HPoint selector names inherit the same all-state public-view theorem, regardless of either discarded backend coordinate. -/
theorem decision_hpoint_view (crypto : Pqxdh.Crypto) (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (left right : HPoint n source P KemSK Value)
    (same : (left.1, clientView left.2.1) = (right.1, clientView right.2.1)) :
    selectionH crypto budget (left.1, left.2.1.ledger) left.2.1 = selectionH crypto budget (right.1, right.2.1.ledger) right.2.1 ∧
      okAt crypto budget filter guess target index false left = okAt crypto budget filter guess target index false right ∧
      tposAt crypto budget target index left = tposAt crypto budget target index right ∧
      (∀ direction, spanAt crypto budget target index direction left = spanAt crypto budget target index direction right) ∧
      candsAt budget target index left = candsAt budget target index right := by
  rcases left with ⟨leftValue, leftClient, leftWord⟩
  rcases right with ⟨rightValue, rightClient, rightWord⟩
  have values := congrArg Prod.fst same
  have clients := congrArg Prod.snd same
  cases values
  exact decision_client_view crypto budget filter guess target leftValue leftClient rightClient clients

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_gate_winning_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_gate_winning_factor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_gate_winning_factor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.publicGate]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_winning_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_winning_factor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_winning_factor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_gate_winning_factor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_factor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_factor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_winning_factor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_gate_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_gate_single


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_ok_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_ok_count

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_ok_count includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_gate_single]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_bad_reject' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_bad_reject

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_bad_reject includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_ok_count,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.clear]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.badResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.badResult

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.badOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.badOut

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.bad_result_factors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.bad_result_factors

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.bad_result_factors includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.bad_factors]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_eligible

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_eligible includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_bad_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_bad_escape

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_bad_escape includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_eligible,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_bad_reject]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.transcript_routing_view' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.transcript_routing_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.transcript_routing_view includes [
  BeaconcryptCore.Computational.PqxdhDeploymentTranscript.findSome_view,
  BeaconcryptCore.Computational.PqxdhDeploymentTranscript.view_respects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.owner_session_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.owner_session_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.owner_session_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.transcript_routing_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_link_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_link_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_link_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.owner_session_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.transcript_routing_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.snapshot_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.snapshot_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.snapshot_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_link_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_test_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_test_fields

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_test_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_fields]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.selection_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.selection_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.selection_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_test_fields,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.snapshot_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_gate_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_gate_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_gate_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_test_fields,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_fields]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_client_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_client_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_client_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.selection_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_gate_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_client_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.piR_fields]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_hpoint_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_hpoint_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_hpoint_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_client_view]
