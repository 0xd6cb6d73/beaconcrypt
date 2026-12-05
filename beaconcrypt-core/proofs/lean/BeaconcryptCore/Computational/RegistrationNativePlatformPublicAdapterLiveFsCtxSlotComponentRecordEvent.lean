-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentClientReadSyntax
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessDefinitions

/-! The original record eligibility, target/span and full disclosed-history candidates are pure upper-state functions. Their exact native HPoint forms are retained by definitional projection; the literal ledger client supplies every local SlotClient law internally, including arbitrary additional pure selection. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG ledgerG)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A ObsT : Type}
variable (crypto : Pqxdh.Crypto) (budget : PqxdhDeploymentInterface.Budget)
variable (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool)
variable (target : Session budget) (winning : Bool)

/-- Exactly the original pure record decision, retaining its public gate, root constructor and sticky flag. -/
noncomputable def ok (result : A × StateG CellService.Handle source KemSK) : Bool :=
  match selectionH crypto budget (result.1, result.2.ledger) result.2 with
  | none => false
  | some selected => publicGate budget filter guess target winning (result.1, result.2.ledger)
      result.2.history selected && decide (selected.root = .root) && !result.2.flag

/-- The original target position from the same final ledger and first snapshot. -/
noncomputable def position (result : A × StateG CellService.Handle source KemSK) : Option (Direction × Nat) :=
  (selectionH crypto budget (result.1, result.2.ledger) result.2).map
    fun selected => (selected.target.direction, selected.target.depth.val)

/-- The original sending span and opposite initial half, with no target/depth condition added. -/
noncomputable def span (direction : Direction) (result : A × StateG CellService.Handle source KemSK) : Nat :=
  match selectionH crypto budget (result.1, result.2.ledger) result.2 with
  | none => 1
  | some selected => directionSpan selected.target.direction selected.target.depth.val direction

/-- All actual final history values are the original record candidates, including material keys and every disclosed root-input block. -/
noncomputable def candidates (result : A × StateG CellService.Handle source KemSK) : List CtxRomAuth.CtxKey :=
  ClientReadSyntax.client_candidates result

/-- Pure upper eligibility is definitionally the original full-native outcome eligibility. -/
theorem ok_native (index : Fin (budget.accept + budget.finish))
    (result : HPoint n source P KemSK A) :
    ok crypto budget filter guess target winning (result.1, result.2.1) =
      okAt crypto budget filter guess target index winning result := rfl

/-- Target selection retains the exact original full-native outcome position. -/
theorem position_native (index : Fin (budget.accept + budget.finish))
    (result : HPoint n source P KemSK A) :
    position crypto budget (result.1, result.2.1) = tposAt crypto budget target index result := rfl

/-- Span selection retains the exact original full-native outcome span. -/
theorem span_native (index : Fin (budget.accept + budget.finish)) (direction : Direction)
    (result : HPoint n source P KemSK A) :
    span crypto budget direction (result.1, result.2.1) = spanAt crypto budget target index direction result := rfl

/-- Candidate selection retains every original final-history candidate. -/
theorem candidates_native (index : Fin (budget.accept + budget.finish))
    (result : HPoint n source P KemSK A) :
    candidates (result.1, result.2.1) = candsAt budget target index result := rfl

/-- The original eligibility gate implies that the actual final core flag is clear. -/
theorem clear (result : A × StateG CellService.Handle source KemSK)
    (accepted : ok crypto budget filter guess target winning result = true) : result.2.flag = false := by
  unfold ok at accepted
  split at accepted
  · cases accepted
  · cases flagged : result.2.flag <;> simp_all

/-- The literal record ledgerG satisfies the client discipline for the ORIGINAL full pure record gate and any further selector. All read/core obligations are internally derived. -/
theorem client (lastOf : ObsT → Option CellService.Handle) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (selector : A × StateG CellService.Handle source KemSK → Bool) :
    SlotClient (ledgerG lastOf crypto serverKid bounds refused) id refused
      (fun result => ok crypto budget filter guess target winning result && selector result) candidates := by
  refine ⟨ClientReadSyntax.ledger_read lastOf crypto serverKid bounds refused,
    ClientReadSyntax.ledger_extends lastOf crypto serverKid bounds refused, ?_, ?_⟩
  · intro result accepted
    exact clear crypto budget filter guess target winning result (Bool.and_eq_true_iff.mp accepted).1
  · intro result value present
    exact List.mem_map.mpr ⟨value, present, rfl⟩

/-- The COMPLETE original key-retaining event is unchanged by erasing only its unused backend coordinate from the pure selectors. Root, both lineage exclusions and target-key conjunct all remain. -/
theorem event_native (world : CellService.World) (index : Fin (budget.accept + budget.finish))
    (selector : A × StateG CellService.Handle source KemSK → Bool)
    (result : HPoint n source P KemSK A)
    (sourceCrypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) :
    CellService.eventK sourceCrypto world
      (fun point => okAt crypto budget filter guess target index winning point && selector (point.1, point.2.1))
      (spanAt crypto budget target index) (candsAt budget target index) (tposAt crypto budget target index) result =
    CellService.eventK sourceCrypto world
      (fun point => ok crypto budget filter guess target winning point && selector point)
      (span crypto budget) candidates (position crypto budget) (result.1, result.2.1) := by
  rfl

/-- For ANY event triple and target-position function, its exact coordinate selector retains the SAME selected-key conjunct. Off-coordinate outcomes are false internally; no selector correctness or event certificate is required. -/
theorem event_at {Result : Type} (sourceCrypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (eligible : Result → Bool) (spans : Direction → Result → Nat)
    (cands : Result → List CtxRomAuth.CtxKey) (tpos : Result → Option (Direction × Nat))
    (coordinate : Direction × Nat) (result : Result) :
    CellService.eventK sourceCrypto world (fun point => eligible point && decide (tpos point = some coordinate))
      spans cands tpos result =
    (CellService.event sourceCrypto world (fun point => eligible point && decide (tpos point = some coordinate))
      spans cands result && !decide (CellService.keyAt sourceCrypto world coordinate ∈ cands result)) := by
  classical
  by_cases selected : tpos result = some coordinate
  · simp only [CellService.eventK, CellService.keyFree, selected]
  · have off : decide (tpos result = some coordinate) = false := by simp only [selected, decide_false]
    simp only [CellService.eventK, CellService.event,
      RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event, off, Bool.and_false, Bool.false_and]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.ok

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.position' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.position

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.span

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.candidates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.candidates

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.ok_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.ok_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.position_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.position_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.span_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.span_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.candidates_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.candidates_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.clear

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.event_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.event_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.event_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.event_at

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.ok includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selectionH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.publicGate]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.position includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selectionH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.span includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.directionSpan]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.candidates includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.client_candidates]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.ok_native includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.ok]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.position_native includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.position]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.span_native includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.span]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.candidates_native includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.candidates]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_read,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_extends,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.clear]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.event_native includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.eventK,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.okAt,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.tposAt]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.event_at includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.eventK,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.keyFree]
