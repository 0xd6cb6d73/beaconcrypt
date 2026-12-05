-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopWordQueries
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopSchedules
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellServiceProbe
/-! A protected completed read invalidates the original root/chain event. The lower run records every answered protected value, while the upper run raises the sticky flag. The target-key conjunct is retained when these facts are applied to the keyed event. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Value : Type}
variable (crypto : FixedHkdfSha512NoSaltSource) (budget : PqxdhDeploymentInterface.Budget)
variable (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
variable (target : Session budget) (index : Fin (budget.accept + budget.finish)) (winning : Bool)

/-- The exact public gate rejects every client whose sticky stopped-read flag is raised. -/
theorem okAt_flag (point : HPoint n source P KemSK Value)
    (accepted : okAt crypto.crypto budget filter guess target index winning point = true) :
    point.2.1.flag = false := by
  unfold okAt at accepted
  split at accepted
  · cases accepted
  · cases flagged : point.2.1.flag <;> simp_all

/-- A recorded protected root or chain is an exact candidate under the prescribed pure span bound. -/
theorem protected_candidate (world : World) (upper : Direction → Nat)
    (point : HPoint n source P KemSK Value) (value : RatchetChain)
    (blocked : ProtectedValue crypto world upper value)
    (recorded : value ∈ RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known [] point.2.1.history)
    (spans : ∀ direction, upper direction ≤ spanAt crypto.crypto budget target index direction point) :
    world.root ∈ candsAt budget target index point ∨
      ∃ direction position, position < spanAt crypto.crypto budget target index direction point ∧
        chainAt crypto (world.start direction) (world.cells direction) position ∈ candsAt budget target index point := by
  have member : RawCtxSelectedQueryTrace.rootVector value ∈ candsAt budget target index point :=
    List.mem_map.mpr ⟨value, recorded, rfl⟩
  rcases blocked with ⟨_positive, rfl⟩ | ⟨direction, position, below, rfl⟩
  · exact Or.inl (by simpa only [RawCtxSelectedQueryTrace.rootVector_concrete] using member)
  · exact Or.inr ⟨direction, position, lt_of_lt_of_le below (spans direction),
      by simpa only [RawCtxSelectedQueryTrace.rootVector_concrete] using member⟩

/-- The lower completed-query invariant excludes the original event on every marked outcome. -/
theorem lower_event_false (world : World) (upper : Direction → Nat)
    (selector : HPoint n source P KemSK Value → Bool)
    (hspan : ∀ point, (okAt crypto.crypto budget filter guess target index winning point && selector point) = true →
      ∀ direction, upper direction ≤ spanAt crypto.crypto budget target index direction point)
    (point : HPoint n source P KemSK Value) (prior : ClientInv (ProtectedValue crypto world upper) point.2.1 true) :
    event crypto world (fun point => okAt crypto.crypto budget filter guess target index winning point && selector point)
      (spanAt crypto.crypto budget target index) (candsAt budget target index) point = false := by
  classical
  by_cases eligible : (okAt crypto.crypto budget filter guess target index winning point && selector point) = true
  · rcases prior rfl with flagged | ⟨value, blocked, recorded⟩
    · have cleared := okAt_flag crypto budget filter guess target index winning point (Bool.and_eq_true_iff.mp eligible).1
      simp [flagged] at cleared
    · have candidate := protected_candidate crypto budget target index world upper point value blocked recorded (hspan point eligible)
      simp only [event, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event, eligible,
        candidate, decide_true, Bool.not_true, Bool.and_false]
  · simp only [event, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event]
    have ineligible : (okAt crypto.crypto budget filter guess target index winning point && selector point) = false :=
      Bool.eq_false_iff.mpr eligible
    simp only [ineligible, Bool.false_and]

/-- The upper completed-query invariant forces the sticky flag on every marked outcome. -/
theorem upper_event_false (world : World) (selector : HPoint n source P KemSK Value → Bool)
    (point : HPoint n source P KemSK Value) (prior : ClientInv (fun _ => False) point.2.1 true) :
    event crypto world (fun point => okAt crypto.crypto budget filter guess target index winning point && selector point)
      (spanAt crypto.crypto budget target index) (candsAt budget target index) point = false := by
  rcases prior rfl with flagged | ⟨_value, impossible, _recorded⟩
  · have rejected : okAt crypto.crypto budget filter guess target index winning point = false := by
      by_cases accepted : okAt crypto.crypto budget filter guess target index winning point = true
      · have cleared := okAt_flag crypto budget filter guess target index winning point accepted
        simp [flagged] at cleared
      · exact Bool.eq_false_iff.mpr accepted
    simp only [event, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event, rejected, Bool.false_and]
  · exact False.elim impossible
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.okAt_flag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.okAt_flag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.protected_candidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.protected_candidate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.lower_event_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.lower_event_false

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.upper_event_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.upper_event_false
