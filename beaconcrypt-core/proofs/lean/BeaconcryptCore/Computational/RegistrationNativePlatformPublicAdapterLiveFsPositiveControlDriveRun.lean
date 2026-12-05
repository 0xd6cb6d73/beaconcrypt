-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlDhControl
/-! The actual bounded Server driver composes an original non-root Word step with its continuation from that step's complete reached observation/H state. These exact local run and support equations retain fuel, failures and divergence; actual prefix proofs supply the phase results internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [AdapterSealPrimitive.Operations]

/-- The complete actual bounded driver in the same cell World and reached state. -/
noncomputable def wordDriveRun (cfg : Runtime n source P KemSK E base) (exposed : Bool) (index : Nat)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) (before : List (Option Handle) × StateH n source P KemSK) :=
  simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
    ((simulateQ (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge exposed index) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before)

/-- The literal bounded non-root driver continues from its own complete reached step state. -/
theorem word_drive_nonroot_run (cfg : Runtime n source P KemSK E base) (exposed : Bool) (index : Nat)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) (before : List (Option Handle) × StateH n source P KemSK)
    (nonroot : ∀ pending, frame.skeleton ≠ .RootKdf pending) :
    wordDriveRun cfg exposed index world stop (fuel + 1) frame before = (do
      let actual ← wordStepRun cfg exposed index world stop frame before
      match actual.1 with
      | .ok next => wordDriveRun cfg exposed index world stop fuel next actual.2
      | .fail error => pure (.fail error, actual.2)
      | .div => pure (.div, actual.2)) := by
  dsimp only [wordDriveRun, wordStepRun]
  rw [nonroot_drive_step fuel frame nonroot]
  simp only [simulateQ_bind, StateT.run_bind]
  congr 1
  funext actual
  cases actual.1 <;> simp only [simulateQ_pure, StateT.run_pure]

/-- One supported actual successful step and its same-state continuation form a supported longer actual bounded driver run. -/
theorem word_drive_extend (cfg : Runtime n source P KemSK E base) (exposed : Bool) (index : Nat)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (fuel : Nat) (frame next : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (before middle : List (Option Handle) × StateH n source P KemSK)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × (List (Option Handle) × StateH n source P KemSK))
    (nonroot : ∀ pending, frame.skeleton ≠ .RootKdf pending)
    (step : (.ok next, middle) ∈ support (wordStepRun cfg exposed index world stop frame before))
    (tail : result ∈ support (wordDriveRun cfg exposed index world stop fuel next middle)) :
    result ∈ support (wordDriveRun cfg exposed index world stop (fuel + 1) frame before) := by
  rw [word_drive_nonroot_run cfg exposed index world stop fuel frame before nonroot, mem_support_bind_iff]
  exact ⟨(.ok next, middle), step, tail⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.wordDriveRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.wordDriveRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.word_drive_nonroot_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.word_drive_nonroot_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.word_drive_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.word_drive_extend
