-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver
/-! The reference driver asks only the Boolean root leaf; the old full-root output channel is unreachable in its complete actual source syntax. The proof follows every source phase and arbitrary optional reply, rather than relying on a source distribution or excluding failed callbacks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old Spec Frame oldLift rootLift drive)

def Ordinary : Old.Domain → Prop
  | (.root _, _) => False
  | _ => True

def Allowed : Spec.Domain → Prop
  | .inl _ => True
  | .inr query => Ordinary query

def BeforeRoot (frame : Frame) : Prop := match frame.skeleton with
  | .RootKdf _ => False
  | _ => True

private theorem continue_all {Value : Type} (result : RustM Value)
    (next : Value → OracleComp Old (RustM Frame))
    (safe : ∀ value, (simulateQ oldLift (next value)).AllQueriesSatisfy Allowed) :
    (simulateQ oldLift (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith result next)).AllQueriesSatisfy Allowed := by
  cases result with
  | ok value => exact safe value
  | fail error => trivial
  | div => trivial

private theorem step_all (frame : Frame) (before : BeforeRoot frame) :
    (simulateQ oldLift (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step frame)).AllQueriesSatisfy Allowed := by
  cases phase : frame.skeleton
  all_goals simp only [BeforeRoot, phase] at before
  case Rejected aborted => simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, phase, simulateQ_pure]; trivial
  case ServerComplete ready => simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, phase, simulateQ_pure]; trivial
  case BeaconComplete ready => simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, phase, simulateQ_pure]; trivial
  all_goals
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, phase]
    apply continue_all
    intro request
    simp [oldLift, Allowed, Ordinary, simulateQ_bind]
  all_goals try solve | simp only [AllQueriesSatisfy, isQueryBound_map_iff, isQueryBound_query_iff, Allowed, Ordinary]
  all_goals intro reply; cases reply <;> trivial

/-- Every actual bounded reference-driver path excludes the old full-root reply channel. Root failure, terminal stutters and arbitrary native/KEM replies all retain the same syntactic exclusion. -/
theorem drive_allowed (fuel : Nat) (frame : Frame) : (drive fuel frame).AllQueriesSatisfy Allowed := by
  induction fuel generalizing frame with
  | zero => trivial
  | succ fuel ih =>
    cases phase : frame.skeleton
    case RootKdf pending =>
      simp only [drive, phase, RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program,
        simulateQ_map, simulateQ_spec_query, rootLift, Functor.map_map, AllQueriesSatisfy,
        isQueryBound_map_iff, isQueryBound_query_iff, Allowed]
    all_goals
      simp only [drive, phase]
      apply allQueriesSatisfy_bind (step_all frame (by simp only [BeforeRoot, phase]))
      intro result
      cases result with
      | ok next => exact ih next
      | fail error => trivial
      | div => trivial

def IsRoot : Spec.Domain → Prop
  | .inl _ => True
  | .inr _ => False
instance : DecidablePred IsRoot := fun query => by cases query <;> dsimp only [IsRoot] <;> infer_instance

private theorem old_zero {Value : Type} (work : OracleComp Old Value) :
    (simulateQ oldLift work).IsQueryBoundP IsRoot 0 := by
  apply (isQueryBoundP_false work 0).simulateQ_of_step (fun _ impossible => impossible.elim)
  intro query _
  simp [oldLift, IsRoot, isQueryBoundP_query_iff]

/-- Every arbitrary-fuel reference driver makes at most one original root-service call, including failures and terminal paths. No root draw or hidden extra lookup is introduced. -/
theorem drive_roots (fuel : Nat) (frame : Frame) : (drive fuel frame).IsQueryBoundP IsRoot 1 := by
  induction fuel generalizing frame with
  | zero => trivial
  | succ fuel ih =>
    cases phase : frame.skeleton
    case RootKdf pending =>
      simp only [drive, phase, RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program,
        simulateQ_map, simulateQ_spec_query, rootLift, Functor.map_map, isQueryBoundP_map_iff,
        isQueryBoundP_query_iff, IsRoot]
      decide
    all_goals
      simp only [drive, phase]
      apply isQueryBoundP_bind (n := 0) (m := 1) (old_zero _)
      intro result _
      cases result with
      | ok next => exact ih next
      | fail error => trivial
      | div => trivial

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.drive_allowed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.drive_allowed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.drive_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.drive_roots
