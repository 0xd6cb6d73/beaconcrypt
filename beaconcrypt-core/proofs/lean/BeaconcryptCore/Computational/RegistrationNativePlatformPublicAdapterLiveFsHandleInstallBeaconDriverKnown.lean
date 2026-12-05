-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconDriverRun
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive
/-! The actual Beacon bounded driver derives root-reference coherence at its terminating root completion. Every ordinary step and every failure retains the full private invariant and both local states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)



variable (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)



omit primitives in
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

local notation "HState" => (RegistrationNativeBeaconFrontend.State source × EnvH) × (List (Option Handle) × StateH n source P KemSK)
local notation "BState" => ((RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots ×
  RegistrationNativeBeaconFrontend.State source) × EnvH) ×
  (RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK)


private theorem beacon_program_inv {Value : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : HState) (result : Value × HState) (prior : InvW cfg.setup.hmac before.2.2)
    (supported : result ∈ support ((simulateQ (beaconDriverFlatH cfg index exposed owner oneTime) work).run before)) :
    InvW cfg.setup.hmac result.2.2.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ prior
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨actual, first, rest⟩ := supported
      exact ih actual.1 actual.2 result
        (beacon_driver_inv cfg index exposed owner oneTime query before actual prior first) rest

/-- Actual Beacon root termination derives coherence of the reached completion and preserves all private fields. -/
theorem beacon_root_completion_inv (pending : agreement.RootKdfPending) (word : RegistrationNativeSecretWord.Word)
    (before : HState)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion × HState)
    (prior : InvW cfg.setup.hmac before.2.2)
    (supported : result ∈ support ((simulateQ (beaconDriverFlatH cfg index exposed owner oneTime)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word))).run before)) :
    InvW cfg.setup.hmac result.2.2.2 ∧
      CompletionKnown cfg.setup.hmac result.2.2.2.2.1 result.2.2.2.1.1 result.1 := by
  rw [beacon_flat_h_program_run] at supported
  simp only [support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact beacon_completion_inv cfg index exposed owner oneTime before.1.1 before.1.2 pending word before.2 actual prior first

/-- The bounded actual Beacon driver derives completion coherence only for its literal root-completed result. -/
theorem beacon_drive_inv (fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame)
    (before : HState)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × HState)
    (prior : InvW cfg.setup.hmac before.2.2)
    (supported : result ∈ support ((simulateQ (beaconDriverFlatH cfg index exposed owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before)) :
    InvW cfg.setup.hmac result.2.2.2 ∧ OutcomeKnown cfg.setup.hmac result.2.2.2 result.1 := by
  refine ⟨beacon_program_inv cfg index exposed owner oneTime _ before result prior supported, ?_⟩
  induction fuel generalizing frame before result with
  | zero =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ True.intro
  | succ fuel ih =>
      cases phase : frame.skeleton
      case RootKdf pending =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, phase,
          simulateQ_map, StateT.run_map, support_map] at supported
        obtain ⟨actual, first, rfl⟩ := supported
        exact (beacon_root_completion_inv cfg index exposed owner oneTime
          (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending pending
            RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) frame.word before actual prior first).2
      all_goals
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, phase,
          simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
        obtain ⟨previous, first, rest⟩ := supported
        have preserved := beacon_program_inv cfg index exposed owner oneTime
          (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift
            (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step frame)) before previous prior first
        cases reply : previous.1 with
        | ok next => exact ih next previous.2 result preserved (by simpa only [reply] using rest)
        | fail failure =>
            simp only [reply, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
            exact rest.symm ▸ True.intro
        | div =>
            simp only [reply, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
            exact rest.symm ▸ True.intro

/-- Actual Beacon admission derives its reached invariant and completion coherence even when admission fails. -/
theorem beacon_admission_inv (fuel : Nat) (entry : RustM agreement.AgreementEffect) (word : RegistrationNativeSecretWord.Word)
    (before : HState)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × HState)
    (prior : InvW cfg.setup.hmac before.2.2)
    (supported : result ∈ support ((simulateQ (beaconDriverFlatH cfg index exposed owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission fuel entry word)).run before)) :
    InvW cfg.setup.hmac result.2.2.2 ∧ OutcomeKnown cfg.setup.hmac result.2.2.2 result.1 := by
  cases entry with
  | ok phase => exact beacon_drive_inv cfg index exposed owner oneTime fuel ⟨phase, word⟩ before result prior supported
  | fail failure =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ ⟨prior, True.intro⟩
  | div =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ ⟨prior, True.intro⟩

/-- Full actual Beacon entry derives every private invariant and reached root capability needed by opening. -/
theorem beacon_entry_inv (authenticated : registration.AuthenticatedResponse) (before : HState)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × HState)
    (prior : InvW cfg.setup.hmac before.2.2)
    (supported : result ∈ support ((simulateQ (beaconDriverFlatH cfg index exposed owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run before)) :
    InvW cfg.setup.hmac result.2.2.2 ∧ OutcomeKnown cfg.setup.hmac result.2.2.2 result.1 :=
  beacon_admission_inv cfg index exposed owner oneTime 9 _ RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial
    before result prior supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_root_completion_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_root_completion_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_drive_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_drive_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_admission_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_admission_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_entry_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_entry_inv
