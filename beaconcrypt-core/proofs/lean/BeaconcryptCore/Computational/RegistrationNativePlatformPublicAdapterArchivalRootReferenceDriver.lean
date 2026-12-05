-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram
/-! The actual bounded Word agreement driver stops at root completion with a reference capability. Earlier native/KEM calls retain their full original optional replies and source effects. Root32 values occur only in the private source interpretation, not the executable completion or root leaf. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots Completion)
abbrev Frame := RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame
abbrev Old := RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec + Old

def rootLift : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec (OracleComp Spec) :=
  fun query => (Spec.query (.inl query) : OracleComp Spec _)
def oldLift : QueryImpl Old (OracleComp Spec) := fun query => (Spec.query (.inr query) : OracleComp Spec _)

def source : QueryImpl Spec (StateT Roots (OracleComp Old)) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.source +
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.actual

inductive Outcome where
  | native (frame : Frame)
  | completed (word : Word) (completion : Completion)

def interpret (roots : Roots) : Outcome → Frame
  | .native frame => frame
  | .completed word completion => ⟨RegistrationNativePlatformPublicAdapterArchivalRootReference.interpret roots completion, word⟩

def observe (roots : Roots) (result : RustM Outcome) : RustM Frame := interpret roots <$> result

def drive : Nat → Frame → OracleComp Spec (RustM Outcome)
  | 0, frame => pure (.ok (.native frame))
  | fuel + 1, frame => match frame.skeleton with
    | .RootKdf original => (fun completed => .ok (.completed frame.word completed)) <$>
        simulateQ rootLift (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program
          (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending original
            RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) frame.word)
    | _ => do
        let result ← simulateQ oldLift (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step frame)
        match result with
        | .ok next => drive fuel next
        | .fail error => pure (.fail error)
        | .div => pure .div

private theorem old_program {Value : Type} (work : OracleComp Old Value) :
    simulateQ source (simulateQ oldLift work) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.actual work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1

private theorem root_program {Value : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec Value) :
    simulateQ source (simulateQ rootLift work) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.source work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1

def Terminal (frame : Frame) : Prop := match frame.skeleton with
  | .Rejected _ | .ServerComplete _ | .BeaconComplete _ => True
  | _ => False

private theorem terminal_step (frame : Frame) (terminal : Terminal frame) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step frame = pure (.ok frame) := by
  cases phase : frame.skeleton <;> simp_all only [Terminal, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step]

/-- Every remaining bounded source iteration after rejection or either completed role is the same pure terminal stutter; no private root must be returned to execute it. -/
theorem terminal_drive (fuel : Nat) (frame : Frame) (terminal : Terminal frame) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel frame = pure (.ok frame) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive, terminal_step frame terminal,
      pure_bind, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith, ih]

private theorem completed_terminal (roots : Roots) (word : Word) (completion : Completion) :
    Terminal ⟨RegistrationNativePlatformPublicAdapterArchivalRootReference.interpret roots completion, word⟩ := by
  cases completion <;> trivial

private theorem completed_drive (roots : Roots) (word : Word) (completion : Completion) (fuel : Nat) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.actual
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel
        ⟨RegistrationNativePlatformPublicAdapterArchivalRootReference.interpret roots completion, word⟩)).run roots =
      pure (.ok (⟨RegistrationNativePlatformPublicAdapterArchivalRootReference.interpret roots completion, word⟩ : Frame), roots) := by
  rw [terminal_drive fuel _ (completed_terminal roots word completion)]
  rfl

/-- The complete actual bounded agreement driver retains every optional branch and native effect while its executable successful result contains a root reference; private root values and cache remain solely in the source interpretation. -/
theorem drive_source (fuel : Nat) (frame : Frame) (roots : Roots) :
    (fun result => (observe result.2 result.1, result.2)) <$>
      (simulateQ source (drive fuel frame)).run roots =
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.actual
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel frame)).run roots := by
  induction fuel generalizing frame roots with
  | zero => simp only [drive, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive,
      simulateQ_pure, StateT.run_pure, map_pure, observe, RawCtxMaterialInterpretation.rust_map_ok, interpret]
  | succ fuel ih =>
    have ordinary :
        (fun result => (observe result.2 result.1, result.2)) <$>
          (simulateQ source (do
            let result ← simulateQ oldLift (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step frame)
            match result with
            | .ok next => drive fuel next
            | .fail error => pure (.fail error)
            | .div => pure .div)).run roots =
          (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.actual
            (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive (fuel + 1) frame)).run roots := by
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive,
        simulateQ_bind, old_program, StateT.run_bind, map_bind]
      apply bind_congr
      rintro ⟨result, after⟩
      cases result with
      | ok next => exact ih next after
      | fail error => rfl
      | div => rfl
    rcases frame with ⟨phase, word⟩
    cases phase
    case RootKdf pending =>
      have rootStep := RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.word_step_source pending word roots
      simp only [drive, simulateQ_map, root_program, StateT.run_map, Functor.map_map,
        observe, RawCtxMaterialInterpretation.rust_map_ok, interpret]
      rw [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive,
        simulateQ_bind, StateT.run_bind, ← rootStep, bind_map_left]
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith,
        completed_drive, bind_pure_comp]
    all_goals simpa only [drive] using ordinary

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.terminal_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.terminal_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive_source
