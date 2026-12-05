-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessDefinitions
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellServiceStop
/-! The prescribed stop schedules protect both initial halves. Ordered schedules agree on every query outside the larger protected set; the public selected depth supplies each concrete span bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open PqxdhJointKdfGame PqxdhSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness

/-- Protect all chains through the chosen depth and the other lineage's initial half. -/
def stopFrom (direction : Direction) (depth : Nat) : Direction → Nat :=
  fun other => if other = direction then depth + 1 else 1

/-- The initial stop protects chain zero in both directions; session/index retain their original notation. -/
def stopAt {budget : PqxdhDeploymentInterface.Budget} (_target : Session budget)
    (_index : Fin (budget.accept + budget.finish)) : Direction → Nat := fun _ => 1

/-- Depth zero is the initial stop for either selected direction. -/
theorem stopFrom_zero {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (direction : Direction) :
    stopFrom direction 0 = stopAt target index := by
  funext other
  simp [stopFrom, stopAt]

/-- Increasing depth increases only the selected direction's threshold. -/
theorem stopFrom_mono (direction : Direction) {lower upper : Nat} (ordered : lower ≤ upper) :
    ∀ other, stopFrom direction lower other ≤ stopFrom direction upper other := by
  intro other
  simp only [stopFrom]
  split <;> omega

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Value : Type}

/-- Every public span includes at least the initial half, even without a selection. -/
theorem span_positive (crypto : Pqxdh.Crypto) (budget : PqxdhDeploymentInterface.Budget)
    (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (point : HPoint n source P KemSK Value) (direction : Direction) :
    1 ≤ spanAt crypto budget target index direction point := by
  unfold spanAt
  split
  · omega
  · unfold directionSpan
    split <;> omega

/-- The initial stop is bounded by every actual public span without a reachability premise. -/
theorem stopAt_span (crypto : Pqxdh.Crypto) (budget : PqxdhDeploymentInterface.Budget)
    (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (point : HPoint n source P KemSK Value) (direction : Direction) :
    stopAt target index direction ≤ spanAt crypto budget target index direction point :=
  span_positive crypto budget target index point direction

/-- A public selected position determines exactly the same directional stop schedule. -/
theorem tpos_span (crypto : Pqxdh.Crypto) (budget : PqxdhDeploymentInterface.Budget)
    (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (point : HPoint n source P KemSK Value) (direction : Direction) (depth : Nat)
    (selected : tposAt crypto budget target index point = some (direction, depth)) :
    ∀ other, spanAt crypto budget target index other point = stopFrom direction depth other := by
  cases found : selectionH crypto budget (point.1, point.2.1.ledger) point.2.1 with
  | none => simp [tposAt, found] at selected
  | some choice =>
    have same : choice.target.direction = direction ∧ choice.target.depth.val = depth := by
      simpa [tposAt, found] using selected
    intro other
    simp [spanAt, found, directionSpan, stopFrom, same.1, same.2]

/-- Two ordered schedules answer every query outside the larger protected set identically. -/
theorem ordered_agree (crypto : FixedHkdfSha512NoSaltSource) (world : World)
    (lower upper : Direction → Nat) (ordered : ∀ direction, lower direction ≤ upper direction) :
    ∀ query, prot upper query = false →
      (impl crypto world lower + coins) query = (impl crypto world upper + coins) query := by
  intro query free
  rcases query with (address | ⟨direction, depth⟩ | ⟨direction, depth⟩ | _) | query
  · rfl
  · rfl
  · have above : ¬ depth < upper direction := by simpa [prot] using free
    have aboveLower : ¬ depth < lower direction := by have := ordered direction; omega
    simp only [QueryImpl.add_apply_inl, impl, above, aboveLower]
  · have zero : ¬ ∃ direction, upper direction ≠ 0 := by simpa [prot] using free
    have zeroLower : ¬ ∃ direction, lower direction ≠ 0 := by
      intro positive
      obtain ⟨direction, positive⟩ := positive
      have upperZero : upper direction = 0 := by simpa using not_not.mp (not_exists.mp zero direction)
      have := ordered direction
      omega
    simp only [QueryImpl.add_apply_inl, impl, zero, zeroLower]
  · rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopAt' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom_zero' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom_mono' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.span_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.span_positive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopAt_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopAt_span

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.tpos_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.tpos_span

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.ordered_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.ordered_agree
