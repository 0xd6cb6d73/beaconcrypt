-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds
/-! Direct source-syntax old-primitive request count for the bounded root-reference agreement driver, independent of optional replies, terminal errors and root-service effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old Spec Frame oldLift rootLift drive)

/-- Exactly the actual pre-root primitive requests of the root-reference driver; its root-service request is a separate category. -/
def DriverOld : Spec.Domain → Prop
  | .inl _ => False
  | .inr _ => True

/-- The primitive request category is decidable from the public interface constructor. -/
instance driverOldDecidable : DecidablePred DriverOld := fun query => by
  cases query <;> simp only [DriverOld] <;> infer_instance

private theorem continue_count {Value : Type} (result : RustM Value)
    (next : Value → OracleComp Old (RustM Frame))
    (bounded : ∀ value, (next value).IsQueryBoundP (fun _ => True) 1) :
    (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith result next).IsQueryBoundP (fun _ => True) 1 := by
  cases result with
  | ok value => exact bounded value
  | fail error | div => trivial

private theorem step_count (frame : Frame) :
    (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step frame).IsQueryBoundP (fun _ => True) 1 := by
  cases phase : frame.skeleton
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, phase]
  case Rejected aborted => trivial
  case ServerComplete ready => trivial
  case BeaconComplete ready => trivial
  all_goals
    apply continue_count
    intro request
    simp only [isQueryBoundP_query_bind_iff, not_true_eq_false, false_or, ite_true, Nat.sub_self]
    constructor
    · exact Nat.le_refl 1
    · intro reply
      first | trivial | (cases reply <;> trivial)

private theorem old_step_count (frame : Frame) :
    (simulateQ oldLift (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step frame)).IsQueryBoundP DriverOld 1 := by
  apply (step_count frame).simulateQ_of_step
  · intro query _
    simp only [oldLift, DriverOld, isQueryBoundP_query_iff]
    exact fun _ => Nat.le_refl 1
  · intro query impossible
    exact False.elim (impossible trivial)

/-- The actual arbitrary-fuel reference driver makes at most one old primitive request per fuel unit; its root completion adds none. -/
theorem driver_old_bound (fuel : Nat) (frame : Frame) :
    (drive fuel frame).IsQueryBoundP DriverOld fuel := by
  induction fuel generalizing frame with
  | zero => trivial
  | succ fuel ih =>
      cases phase : frame.skeleton
      case RootKdf pending =>
        simp only [drive, phase, RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program,
          simulateQ_map, simulateQ_spec_query, rootLift, Functor.map_map, isQueryBoundP_map_iff,
          isQueryBoundP_query_iff, DriverOld]
        intro impossible
        exact impossible.elim
      all_goals
        simp only [drive, phase]
        rw [Nat.add_comm fuel 1]
        apply isQueryBoundP_bind (old_step_count frame)
        intro result _
        cases result with
        | ok next => exact ih next
        | fail error | div => trivial

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.DriverOld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.DriverOld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.driverOldDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.driverOldDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.driver_old_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.driver_old_bound
