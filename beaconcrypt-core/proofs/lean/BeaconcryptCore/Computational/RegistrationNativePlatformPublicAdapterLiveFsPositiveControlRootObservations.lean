-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlClientRootTable
/-! The actual root callback appends the SAME returned handle that it writes under the completed reference. All support statements retain the entire reached H state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativeSecretWord (Word)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- An actual present root-leaf reply is the exact handle written under its original request key. -/
theorem root_leaf_written (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : Word) (before : StateH n source P KemSK)
    (result : Option CellService.Handle × StateH n source P KemSK) (handle : CellService.Handle)
    (supported : result ∈ support ((rootLeafH hmac index request word).run before))
    (returned : result.1 = some handle) :
    result.2.1.1.roots (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word) = handle := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · rw [leaf_admitted hmac index request word before admitted, support_map] at supported
    obtain ⟨actual, called, rfl⟩ := supported
    change some actual.1 = some handle at returned
    have same := Option.some.inj returned
    change (Function.update before.1.1.roots
      (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word) actual.1)
      (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word) = handle
    simpa [Function.update] using same
  · rw [leaf_refused hmac index request word before admitted, mem_support_pure_iff] at supported
    subst result
    cases returned

/-- The actual pending request always records its same optional reply, and every present reply agrees with the reached reference map. -/
theorem root_program_reported (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (pending : agreement.RootKdfPending) (word : Word)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : Bool × (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((rootProgramH hmac index (pending, word)).run before)) :
    ∃ reply : Option CellService.Handle,
      result.1 = reply.isSome ∧ result.2.1 = before.1 ++ [reply] ∧
      ∀ handle, reply = some handle → result.2.2.1.1.roots
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.key pending word) = handle := by
  have fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request pending) := by
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed,
      RegistrationNativePlatformPublicAdapterArchivalRootReference.request, PqxdhRefinement.absBytes_PQXDH_INFO]
  simp only [rootProgramH, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  refine ⟨actual.1, rfl, ?_, ?_⟩
  · simp only [fixed, ite_true]
  · intro handle returned
    exact root_leaf_written hmac index _ word before.2 actual handle called returned


private theorem beacon_resume_fields (pending : agreement.RootKdfPending) (word : Word) (present : Bool)
    (completed : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (returned : RegistrationNativePlatformPublicAdapterArchivalRootReference.resume pending word present = .beacon completed) :
    completed.reference = RegistrationNativePlatformPublicAdapterArchivalRootReference.key pending word ∧ present = true := by
  cases pending with
  | mk candidate =>
    cases candidate <;> cases present <;> cases returned
    exact ⟨rfl, rfl⟩

/-- A SAME supported completed Beacon root program ends with the exact handle stored under that completed reference. -/
theorem beacon_root_program_last (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (pending : agreement.RootKdfPending) (word : Word)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (completed : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (supported : result ∈ support ((simulateQ (rootProgramH hmac index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word)).run before))
    (returned : result.1 = .beacon completed) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last result.2.1 =
      some (result.2.2.1.1.roots completed.reference) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program,
    simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  obtain ⟨reply, present, observed, written⟩ := root_program_reported hmac index pending word before actual called
  obtain ⟨reference, truth⟩ := beacon_resume_fields pending word actual.1 completed returned
  rw [present] at truth
  cases reply with
  | none => cases truth
  | some handle =>
    rw [reference, written handle rfl, observed]
    rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last, List.foldl_append]
    rfl


variable {E I : Type} {base : OracleSpec I} [AdapterSealPrimitive.Operations]
local notation "BState" => (RegistrationNativeBeaconFrontend.State source × EnvH) ×
  (List (Option CellService.Handle) × StateH n source P KemSK)

/-- Every actually completed bounded Beacon driver result retains the last returned root handle at that same completed reference. -/
theorem beacon_drive_last (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame)
    (before : BState)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × BState)
    (word : Word) (completed : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconDriverFlatH cfg index exposed owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before))
    (returned : result.1 = .ok (.completed word (.beacon completed))) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last result.2.2.1 =
      some (result.2.2.2.1.1.roots completed.reference) := by
  induction fuel generalizing frame before result with
  | zero =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst result
    cases returned
  | succ fuel ih =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive] at supported
    split at supported
    · rw [simulateQ_map, StateT.run_map, beacon_root_flat_program_run,
        Functor.map_map, support_map] at supported
      obtain ⟨actual, called, rfl⟩ := supported
      have actualReturned : actual.1 = .beacon completed :=
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome.completed.inj
          (RustM.ok.inj returned)).2
      exact beacon_root_program_last cfg.setup.hmac index _ frame.word before.2 actual completed called actualReturned
    · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨actual, called, rest⟩ := supported
      rcases actual with ⟨outcome, after⟩
      cases outcome with
      | ok next => exact ih next after result rest returned
      | fail error =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        subst result
        cases returned
      | div =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        subst result
        cases returned


/-- The literal nine-fuel nested Entry keeps that SAME last handle under any same outer cell interpreter. -/
theorem beacon_entry_last (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (cells : QueryImpl CellSpec ProbComp)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (word : Word) (completed : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (supported : result ∈ support (simulateQ cells
      ((((simulateQ (beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime index)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run owners).run environment).run before)))
    (returned : result.1.1.1 = .ok (.completed word (.beacon completed))) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last result.2.1 =
      some (result.2.2.1.1.roots completed.reference) := by
  have raw := PqxdhDeploymentEnvironment.support_simulateQ_subset cells _ supported
  let reached := (result.1.1.1, ((result.1.1.2, result.1.2), result.2))
  have flat : reached ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconDriverFlatH cfg index exposed owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run
        ((owners, environment), before)) := by
    rw [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_flat_h_program_run, support_map]
    exact ⟨result, raw, rfl⟩
  cases start : agreement.begin_beacon_agreement authenticated with
  | ok phase =>
    have entry : RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated =
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive 9
          ⟨phase, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩ := by
      rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission.eq_def, start]
    rw [entry] at flat
    exact beacon_drive_last cfg index exposed owner oneTime 9 _ _ reached word completed flat returned
  | fail error =>
    have entry : RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated =
        pure (.fail error) := by
      rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission.eq_def, start]
    rw [entry, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at flat
    have impossible := congrArg Prod.fst flat
    change result.1.1.1 = .fail error at impossible
    rw [returned] at impossible
    cases impossible
  | div =>
    have entry : RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated =
        pure .div := by
      rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission.eq_def, start]
    rw [entry, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at flat
    have impossible := congrArg Prod.fst flat
    change result.1.1.1 = .div at impossible
    rw [returned] at impossible
    cases impossible

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_leaf_written' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_leaf_written
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_program_reported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_program_reported
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_root_program_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_root_program_last
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_drive_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_drive_last
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_entry_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_entry_last
