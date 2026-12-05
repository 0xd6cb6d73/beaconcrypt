-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessFreshness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
/-! The public gate reuses the original first snapshot and exact public routing. It checks the original structural freshness, winning bit and stopped-read flag, with the selected root constructor. The target key is checked separately by the accepted post-run cell probe. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open PqxdhJointKdfGame PqxdhSecretInputKdf
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session Witness StructFresh SingleTest)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (StateH)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness (Selection)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Value : Type}

/-- The complete original handle outcome; no annotation or secret material field is added. -/
abbrev HPoint (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK Value : Type) :=
  Value × (StateG Handle source KemSK × StateH n source P KemSK)

/-- Selection uses exactly the original head snapshot, final transcript and public routing. -/
noncomputable def selectionH (crypto : Pqxdh.Crypto) (budget : Budget) {Root : Type}
    (value : Value × RegistrationNativeLedger.State) (state : StateG Root source KemSK) : Option (Selection budget Root) :=
  state.snapshots.head?.bind fun snapshot =>
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.select budget value
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.asView crypto value.2.ledger.transcript snapshot)

/-- Structural freshness uses the exact selected owner and tokens and needs no blocked byte list. -/
def publicWitness {budget : Budget} {Root : Type} (selected : Selection budget Root) : Witness budget :=
  ⟨selected.target, selected.owner, selected.tokens, []⟩

open Classical in
/-- All original public eligibility and winning conditions, before the byte and constructor tests. -/
noncomputable def publicGate (budget : Budget) {Root : Type} (filter : RegistrationNativeLorEvents.Filter Value)
    (guess : Value → Bool) (target : Session budget) (winning : Bool)
    (value : Value × RegistrationNativeLedger.State) (history : History source KemSK)
    (selected : Selection budget Root) : Bool :=
  decide (filter (value.1, value.2.transcript.map RegistrationNativeLedgerHiding.view) = true ∧
    SingleTest value.2 ∧ selected.target.session = target ∧ StructFresh (publicWitness selected) history ∧
    (winning = true → value.2.ledger.test.map PqxdhDeploymentSecrecy.TestState.bit = some (guess value.1)))

open Classical in
/-- The exact public decision has no world or target-material argument. -/
noncomputable def okAt (crypto : Pqxdh.Crypto) (budget : Budget) (filter : RegistrationNativeLorEvents.Filter Value)
    (guess : Value → Bool) (target : Session budget) (_index : Fin (budget.accept + budget.finish))
    (winning : Bool) (point : HPoint n source P KemSK Value) : Bool :=
  match selectionH crypto budget (point.1, point.2.1.ledger) point.2.1 with
  | none => false
  | some selected => publicGate budget filter guess target winning (point.1, point.2.1.ledger)
      point.2.1.history selected && decide (selected.root = .root) && !point.2.1.flag

/-- The tested position is read only from the same world-free public selection. -/
noncomputable def tposAt (crypto : Pqxdh.Crypto) (budget : Budget) (_target : Session budget)
    (_index : Fin (budget.accept + budget.finish)) (point : HPoint n source P KemSK Value) : Option (Direction × Nat) :=
  (selectionH crypto budget (point.1, point.2.1.ledger) point.2.1).map
    fun selected => (selected.target.direction, selected.target.depth.val)

/-- The selected sending direction spans its tested depth and the other spans its initial half. -/
noncomputable def spanAt (crypto : Pqxdh.Crypto) (budget : Budget) (_target : Session budget)
    (_index : Fin (budget.accept + budget.finish)) (direction : Direction)
    (point : HPoint n source P KemSK Value) : Nat :=
  match selectionH crypto budget (point.1, point.2.1.ledger) point.2.1 with
  | none => 1
  | some selected => directionSpan selected.target.direction selected.target.depth.val direction

/-- Candidates are exactly all original final disclosed values, including every root-input block. -/
noncomputable def candsAt (budget : Budget) (_target : Session budget)
    (_index : Fin (budget.accept + budget.finish)) (point : HPoint n source P KemSK Value) : List RootOutput :=
  (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known [] point.2.1.history).map
    RawCtxSelectedQueryTrace.rootVector

/-- A true public decision supplies a selected position below the original depth bound. -/
theorem okAt_tpos (crypto : Pqxdh.Crypto) (budget : Budget) (filter : RegistrationNativeLorEvents.Filter Value)
    (guess : Value → Bool) (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (winning : Bool) (point : HPoint n source P KemSK Value)
    (accepted : okAt crypto budget filter guess target index winning point = true) :
    ∃ direction position, position < RegistrationNativePlatformPublicAdapterLiveFsEvents.depthBound budget ∧
      tposAt crypto budget target index point = some (direction, position) := by
  cases found : selectionH crypto budget (point.1, point.2.1.ledger) point.2.1 with
  | none => simp [okAt, found] at accepted
  | some selected =>
    exact ⟨selected.target.direction, selected.target.depth.val, selected.target.depth.isLt,
      by simp [tposAt, found]⟩

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.HPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.HPoint
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selectionH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selectionH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.publicWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.publicWitness
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.publicGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.publicGate
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.okAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.okAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.tposAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.tposAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.spanAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.spanAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.candsAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.candsAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.okAt_tpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.okAt_tpos
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
