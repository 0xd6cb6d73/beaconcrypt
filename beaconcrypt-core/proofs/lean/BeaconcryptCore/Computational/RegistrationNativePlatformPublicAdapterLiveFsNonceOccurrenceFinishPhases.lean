-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrencePhases
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconFinishHandler

/-! Actual opening, installation and rejection retain the current local owner state except for the explicit established transition. All lower state and Rust refusal branches remain the original computations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhJointKdfGame PqxdhRecordLiftInterface
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Physical rejection keeps the actual local owner list while retaining its changed Word state. -/
theorem rejected_owners {A : Type} (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.rejectedBase owner reply owners environment before)) :
    result.1.1.2 = owners := by
  simp only [Component.BeaconFinish.rejectedBase, support_map] at supported
  obtain ⟨original, _, rfl⟩ := supported
  rfl

/-- Actual installation changes the physical Word and retains the current detached owner list. -/
theorem beaconInstall_owners (owner : Nat) (shell : BeaconShell) (kernel : Kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Bool × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.beaconInstallBase owner shell kernel owners environment before)) :
    result.1.1.2 = owners := by
  simp only [Component.BeaconFinish.beaconInstallBase, support_map] at supported
  obtain ⟨original, _, rfl⟩ := supported
  rfl

/-- The entered first-payload opening preserves the current owner list on every reply. -/
theorem payloadSuffix_owners
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (send receive next : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (material : RawCtxSelectedMessageKey.Slot) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (core.result.Result
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted) ×
        RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.InitialOpening.payloadSuffix ready send receive next material context owners environment before)) :
    result.1.1.2 = owners := by
  simp only [Component.InitialOpening.payloadSuffix, support_map] at supported
  obtain ⟨original, _, rfl⟩ := supported
  rfl

/-- Root lookup, initial cell derivation and actual payload opening retain current owners. -/
theorem cellOpening_owners (kdf : FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (core.result.Result
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted) ×
        RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.InitialOpening.cellOpening kdf ready context owners environment before)) :
    result.1.1.2 = owners := by
  unfold Component.InitialOpening.cellOpening at supported
  split at supported
  next =>
    simp only [support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  next first second _ =>
    rw [mem_support_bind_iff] at supported
    obtain ⟨derived, _, supported⟩ := supported
    exact payloadSuffix_owners ready second first derived.1 derived.2 context owners environment before result supported

/-- Every original first-opening branch retains the current owners, including parse refusal. -/
theorem initialOpening_owners (kdf : FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (core.result.Result
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted) ×
        RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.InitialOpening.initialOpening kdf ready owners environment before)) :
    result.1.1.2 = owners := by
  unfold Component.InitialOpening.initialOpening at supported
  split at supported
  next =>
    simp only [support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  next =>
    simp only [support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  next =>
    simp only [support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  next context _ =>
    unfold Component.InitialOpening.kdfOpening at supported
    exact cellOpening_owners kdf ready context owners _ before result supported

/-- Only successful installation changes the detached owner phase, and it sets Established. -/
theorem installSuffix_owners (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (copied : alloc.vec.Vec U8) (installed : Bool)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.installSuffix index owner completed copied installed owners environment before)) :
    result.1.1.2 = if installed then
      (match owners[index]? with
        | none => owners
        | some current => owners.set index
            {current with phase := .established ⟨completed.control, completed.binding, completed.application⟩})
      else owners := by
  cases installed with
  | false =>
    simp only [Component.BeaconFinish.installSuffix, Bool.false_eq_true, ite_false] at supported ⊢
    exact rejected_owners owner _ owners environment before result supported
  | true =>
    change result ∈ support
      ((((Component.BeaconFinish.installSuffix index owner completed copied true).run owners).run environment).run before) at supported
    simp only [Component.BeaconFinish.installSuffix, ite_true, StateT.run_map] at supported
    rw [support_map] at supported
    obtain ⟨original, phaseSupported, rfl⟩ := supported
    change original ∈ support
      (Component.BeaconFinish.phaseBase index
        (.established ⟨completed.control, completed.binding, completed.application⟩) owners environment before) at phaseSupported
    rw [phaseBase_full] at phaseSupported
    simp only [support_pure, Set.mem_singleton_iff] at phaseSupported
    subst original
    rfl

/-- Copy/install refusal keeps current owners; a successful continuation only sets Established. -/
theorem installContinuation_owners (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.installContinuation index owner completed owners environment before)) :
    result.1.1.2 = owners ∨ result.1.1.2 = (match owners[index]? with
      | none => owners
      | some current => owners.set index
          {current with phase := .established ⟨completed.control, completed.binding, completed.application⟩}) := by
  cases copyResult : CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | fail error =>
    simp only [Component.BeaconFinish.installContinuation, copyResult] at supported
    subst result
    exact Or.inl rfl
  | div =>
    simp only [Component.BeaconFinish.installContinuation, copyResult] at supported
    subst result
    exact Or.inl rfl
  | ok copied =>
    simp only [Component.BeaconFinish.installContinuation, copyResult] at supported
    change result ∈ support
      ((((do
        let installed ← Component.BeaconFinish.beaconInstallBase owner.worldOwner
          ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ completed.kernel
        Component.BeaconFinish.installSuffix index owner completed copied installed).run owners).run environment).run before) at supported
    simp only [StateT.run_bind] at supported
    rw [mem_support_bind_iff] at supported
    obtain ⟨installed, installSupported, supported⟩ := supported
    have sameOwners := beaconInstall_owners owner.worldOwner _ completed.kernel owners environment before installed installSupported
    have suffix := installSuffix_owners index owner completed copied installed.1.1.1
      installed.1.1.2 installed.1.2 installed.2 result supported
    rw [sameOwners] at suffix
    by_cases yes : installed.1.1.1 = true
    · rw [ite_eq_left yes] at suffix
      exact Or.inr suffix
    · rw [ite_eq_right yes] at suffix
      exact Or.inl suffix

/-- The opening result continuation either retains owners or performs its explicit Established update. -/
theorem afterOpening_owners (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (opened : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.afterOpening index owner opened owners environment before)) :
    result.1.1.2 = owners ∨ ∃ completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel,
      result.1.1.2 = (match owners[index]? with
        | none => owners
        | some current => owners.set index
            {current with phase := .established ⟨completed.control, completed.binding, completed.application⟩}) := by
  cases opened with
  | fail error =>
    exact Or.inl (rejected_owners owner _ owners environment before result supported)
  | div =>
    exact Or.inl (rejected_owners owner _ owners environment before result supported)
  | ok reply =>
    cases reply with
    | Err aborted =>
      exact Or.inl (rejected_owners owner _ owners environment before result supported)
    | Ok completed =>
      obtain same | changed := installContinuation_owners index owner completed owners environment before result supported
      · exact Or.inl same
      · exact Or.inr ⟨completed, changed⟩

/-- Every real post-agreement branch preserves the consumed phase or changes it to Established. -/
theorem post_owners (kdf : FixedHkdfSha512NoSaltSource) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.post kdf index owner ready owners environment before)) :
    result.1.1.2 = owners ∨ ∃ completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel,
      result.1.1.2 = (match owners[index]? with
        | none => owners
        | some current => owners.set index
            {current with phase := .established ⟨completed.control, completed.binding, completed.application⟩}) := by
  cases ready with
  | fail error =>
    exact Or.inl (rejected_owners owner _ owners environment before result supported)
  | div =>
    exact Or.inl (rejected_owners owner _ owners environment before result supported)
  | ok reply =>
    cases reply with
    | none =>
      exact Or.inl (rejected_owners owner _ owners environment before result supported)
    | some value =>
      change result ∈ support
        ((((do
          let opened ← Component.InitialOpening.initialOpening kdf value
          Component.BeaconFinish.afterOpening index owner opened).run owners).run environment).run before) at supported
      simp only [StateT.run_bind] at supported
      rw [mem_support_bind_iff] at supported
      obtain ⟨opened, openingSupported, supported⟩ := supported
      have sameOwners := initialOpening_owners kdf value owners environment before opened openingSupported
      have afterOpening := afterOpening_owners index owner opened.1.1.1 opened.1.1.2
        opened.1.2 opened.2 result supported
      rw [sameOwners] at afterOpening
      exact afterOpening

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.rejected_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.rejected_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beaconInstall_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beaconInstall_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.payloadSuffix_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.payloadSuffix_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cellOpening_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cellOpening_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialOpening_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialOpening_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installSuffix_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installSuffix_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installContinuation_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installContinuation_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.afterOpening_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.afterOpening_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.post_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.post_owners

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cellOpening_owners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.payloadSuffix_owners]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialOpening_owners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cellOpening_owners]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installContinuation_owners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beaconInstall_owners,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installSuffix_owners]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.afterOpening_owners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installContinuation_owners,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.rejected_owners]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.post_owners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialOpening_owners,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.afterOpening_owners]
