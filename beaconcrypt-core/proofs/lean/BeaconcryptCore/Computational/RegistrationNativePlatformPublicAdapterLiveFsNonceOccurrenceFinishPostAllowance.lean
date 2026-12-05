-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceFinishBirthAllowance

/-! Actual physical rejection cannot increase sender allowance. The real copy/install/publication suffix pays only its supplied completed kernel, then the original initial-opening result supplies that kernel's directional root credit internally. Whole Finish and total selected-owner lifetime remain downstream joins. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion (Completed)
open PqxdhRecordLiftInterface
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
variable (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
variable (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

private theorem finish_post_map_apply {X Y S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = (fun actual => (f actual.1, actual.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

private theorem advance_abort_allowance (index : Nat) (before : RecordState n)
    (result : Bool × RecordState n)
    (supported : result ∈ support ((effects (.inr (.advanceOwner index .aborted))).run before)) :
    recordAllowance direction ordinal result.2 ≤ recordAllowance direction ordinal before := by
  cases found : before.owners[index]? with
  | none =>
    simp only [effects, capability, StateT.run, chargeKind, found, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact Nat.le_refl _
  | some old => cases old with
    | established shell kernel =>
      simp only [effects, capability, StateT.run, chargeKind, found, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact Nat.le_refl _
    | inactive previous =>
      by_cases legal : PqxdhRecordLiftWorld.LegalAdvance previous .aborted
      · simp only [effects, capability, StateT.run, chargeKind, found, ite_eq_left legal,
          support_pure, Set.mem_singleton_iff] at supported
        subst result
        have paid := record_allowance_owner_set direction ordinal before index (.inactive previous) (.inactive .aborted) 0 found (by rfl)
        simpa only [Nat.zero_add, recordAllowance] using paid
      · simp only [effects, capability, StateT.run, chargeKind, found, ite_eq_right legal,
          support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact Nat.le_refl _

/-- The actual physical aborted-owner effect retains its guards and can only retain or lower physical sender allowance. -/
theorem finish_rejected_allowance (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.rejectedBase owner reply owners environment before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world := by
  simp only [Component.BeaconFinish.rejectedBase, Component.World.maskedQueries, Component.finishNative,
    StateT.run, support_map] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  simp only [Component.World.queries] at entered
  obtain ⟨unmasked, entered, rfl⟩ := entered
  change unmasked ∈ support ((worldWork (effects (.inr (.advanceOwner owner.worldOwner .aborted)))).run before.2) at entered
  rw [world_work_run] at entered
  simp only [support_map] at entered
  obtain ⟨raw, queried, rfl⟩ := entered
  exact advance_abort_allowance direction ordinal owner.worldOwner before.2.1.1.server.world.world raw queried

/-- The actual Beacon installer adds only its supplied kernel potential, keeping its complete reached local/observed/Word result. -/
theorem finish_beacon_install_allowance (owner : Nat) (shell : BeaconShell) (kernel : Kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Bool × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.beaconInstallBase owner shell kernel owners environment before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world + sendPotential direction ordinal kernel.send_chain := by
  simp only [Component.BeaconFinish.beaconInstallBase, Component.BeaconFinish.beaconInstallWord,
    StateT.run, support_map, support_pure] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  simp only [Set.mem_singleton_iff] at entered
  subst actual
  exact install_beacon_allowance direction ordinal owner shell kernel before.2.1.1.server.world.world

/-- Actual installation publication changes its local phase or performs physical rejection without adding sender allowance. -/
theorem finish_install_suffix_allowance (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : Completed Kernel) (copied : alloc.vec.Vec U8) (installed : Bool)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.installSuffix index owner completed copied installed owners environment before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world := by
  cases installed with
  | false => exact finish_rejected_allowance direction ordinal owner _ owners environment before result supported
  | true =>
    simp only [Component.BeaconFinish.installSuffix, ite_true, finish_post_map_apply,
      Component.BeaconFinish.phaseBase, map_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact Nat.le_refl _

/-- One complete copy/typed-install/continuation execution adds at most the SAME completed kernel sender potential. -/
theorem finish_install_continuation_allowance (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : Completed Kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.installContinuation index owner completed owners environment before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world + sendPotential direction ordinal completed.kernel.send_chain := by
  cases copiedRun : CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | fail error =>
    simp only [Component.BeaconFinish.installContinuation, copiedRun] at supported
    subst result
    exact Nat.le_add_right _ _
  | div =>
    simp only [Component.BeaconFinish.installContinuation, copiedRun] at supported
    subst result
    exact Nat.le_add_right _ _
  | ok copied =>
    simp only [Component.BeaconFinish.installContinuation, copiedRun] at supported
    change result ∈ support ((((do
      let installed ← Component.BeaconFinish.beaconInstallBase owner.worldOwner
        ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ completed.kernel
      Component.BeaconFinish.installSuffix index owner completed copied installed).run owners).run environment).run before) at supported
    simp only [StateT.run_bind] at supported
    rw [mem_support_bind_iff] at supported
    obtain ⟨installed, entered, continued⟩ := supported
    have paid := finish_beacon_install_allowance direction ordinal owner.worldOwner _ completed.kernel
      owners environment before installed entered
    have suffix := finish_install_suffix_allowance direction ordinal index owner completed copied installed.1.1.1
      installed.1.1.2 installed.1.2 installed.2 result continued
    exact suffix.trans paid

/-- Only an actual successful opening can contribute its SAME completed sender potential to the suffix. -/
def openingCompletionCredit (direction : Direction) (ordinal : Nat) :
    RustM (core.result.Result (Completed Kernel) pqxdh.BeaconAborted) → Nat
  | .ok (.Ok completed) => sendPotential direction ordinal completed.kernel.send_chain
  | _ => 0

/-- The actual post controller can receive directional birth credit only from its supplied successful reference. -/
def beaconPostCredit (direction : Direction)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (before : State n source P KemSK) : Nat :=
  match ready with
  | .ok (some value) => birthRoleCredit direction true (before.1.1.roots value.reference)
  | _ => 0

/-- Every actual opening-result continuation pays at most its own successful completed kernel's sender potential. -/
theorem finish_after_opening_allowance (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (opened : RustM (core.result.Result (Completed Kernel) pqxdh.BeaconAborted))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.afterOpening index owner opened owners environment before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world + openingCompletionCredit direction ordinal opened := by
  cases opened with
  | fail error => exact finish_rejected_allowance direction ordinal owner _ owners environment before result supported
  | div => exact finish_rejected_allowance direction ordinal owner _ owners environment before result supported
  | ok outcome => cases outcome with
    | Err previous => exact finish_rejected_allowance direction ordinal owner _ owners environment before result supported
    | Ok completed => exact finish_install_continuation_allowance direction ordinal index owner completed owners environment before result supported

/-- One complete actual initial opening→copy/install/post execution pays from the SAME entering stored reference internally. -/
theorem finish_post_allowance (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.post kdf index owner ready owners environment before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world + beaconPostCredit direction ready before.2 := by
  cases ready with
  | fail error => exact finish_rejected_allowance direction ordinal owner _ owners environment before result supported
  | div => exact finish_rejected_allowance direction ordinal owner _ owners environment before result supported
  | ok outcome => cases outcome with
    | none => exact finish_rejected_allowance direction ordinal owner _ owners environment before result supported
    | some value =>
      change result ∈ support ((((do
        let opened ← Component.InitialOpening.initialOpening kdf value
        Component.BeaconFinish.afterOpening index owner opened).run owners).run environment).run before) at supported
      simp only [StateT.run_bind] at supported
      rw [mem_support_bind_iff] at supported
      obtain ⟨actual, entered, continued⟩ := supported
      have frame := finish_initial_opening_physical_frame kdf value owners environment before actual entered
      have allowance := record_allowance_frame direction ordinal before.2.1.1.server.world.world actual.2.2.1.1.server.world.world
        (congrArg Prod.fst frame) (congrArg Prod.snd frame)
      have paid := finish_after_opening_allowance direction ordinal index owner actual.1.1.1
        actual.1.1.2 actual.1.2 actual.2 result continued
      have credit : openingCompletionCredit direction ordinal actual.1.1.1 ≤
          birthRoleCredit direction true (before.2.1.1.roots value.reference) := by
        cases opened : actual.1.1.1 with
        | fail error => exact Nat.zero_le _
        | div => exact Nat.zero_le _
        | ok outcome => cases outcome with
          | Err previous => exact Nat.zero_le _
          | Ok completed =>
            exact Nat.le_of_eq (finish_initial_opening_sender_credit kdf direction ordinal value owners environment
              before actual entered completed opened)
      rw [allowance] at paid
      exact paid.trans (Nat.add_le_add_left credit _)

/-- Whole-result compilation retains that same actual post execution and its entering-reference birth allowance. -/
theorem compiled_finish_post_allowance (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat)
    (result : (((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((((Component.BeaconFinish.post kdf index owner ready).run owners).run environment).run before))).run counter)) :
    recordAllowance direction ordinal result.1.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world + beaconPostCredit direction ready before.2 :=
  finish_post_allowance kdf direction ordinal index owner ready owners environment before result.1
    (compiled_service_forward_support kdf world stop direction ordinal _ counter result supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_rejected_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_rejected_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_beacon_install_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_beacon_install_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_install_suffix_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_install_suffix_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_install_continuation_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_install_continuation_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.openingCompletionCredit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.openingCompletionCredit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beaconPostCredit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beaconPostCredit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_after_opening_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_after_opening_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_post_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_post_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_rejected_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_allowance_owner_set]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_beacon_install_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.install_beacon_allowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_install_suffix_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_rejected_allowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_install_continuation_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_beacon_install_allowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.openingCompletionCredit includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.sendPotential]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beaconPostCredit includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birthRoleCredit]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_after_opening_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_install_continuation_allowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_initial_opening_sender_credit]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_post_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_allowance]
