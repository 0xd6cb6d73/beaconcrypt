-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkFinishLeaves

/-! The actual first-opening controller preserves both chains, reached material and all parse/hash/open/refusal branches. Its finite original source suffix is counted internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService

open CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

private theorem private_open_queries {Send Receive : Type}
    (agreement : agreement.BeaconAgreement)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.Pending Send Receive) :
    (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.program agreement pending).IsTotalQueryBound 1 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.program
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.continueWith
  repeat' (
    try dsimp only
    first
      | trivial
      | split
      | (rw [isTotalQueryBound_query_bind_iff]
         refine ⟨by decide, ?_⟩
         intro reply))

private theorem commitment_open_queries {Send Receive : Type}
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.Pending Send Receive)
    (transcript : commitment.CommitmentTranscript) :
    (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.commitment ready pending transcript).IsTotalQueryBound 2 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.commitment
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.program
  apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 1)
  · exact (isQueryBound_query_iff _ 1 (fun _ b => 0 < b) (fun _ b => b - 1)).2 (by decide)
  · intro digest
    split
    · exact private_open_queries _ pending
    · trivial

private theorem continue_open_budget (action : RustM A)
    (next : A → BM (n := n) (source := source) (P := P) (KemSK := KemSK) OpenResultH)
    (cap : Nat)
    (bounded : ∀ value owners env before, ((((next value).run owners).run env).run before).IsTotalQueryBound cap)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((continueOpenH action next).run owners).run env).run before).IsTotalQueryBound cap := by
  cases action with
  | fail error => trivial
  | div => trivial
  | ok value => exact bounded value owners env before

private theorem continue_open_result_budget (action : RustM (core.result.Result A pqxdh.BeaconAborted))
    (next : A → BM (n := n) (source := source) (P := P) (KemSK := KemSK) OpenResultH)
    (cap : Nat)
    (bounded : ∀ value owners env before, ((((next value).run owners).run env).run before).IsTotalQueryBound cap)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((continueOpenResultH action next).run owners).run env).run before).IsTotalQueryBound cap := by
  cases action with
  | fail error => trivial
  | div => trivial
  | ok value => cases value with
    | Err aborted => trivial
    | Ok value => exact bounded value owners env before

private theorem birth_in_word_budget (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (beacon : Bool) (rootHandle : Handle) (before : StateH n source P KemSK) :
    ((StateT.lift (prepareBirthH kdf beacon rootHandle) :
      HM (n := n) (source := source) (P := P) (KemSK := KemSK) _).run before).IsTotalQueryBound 1 := by
  simpa only [StateT.run_lift, bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using
    birth_cost kdf beacon rootHandle

/-- The reached first cell keeps both opaque chains and actual material before the two-call commitment/open suffix. -/
theorem opening_cell_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (committed : registration.BeaconRecordCommitment)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((openingCellH setup wire ready committed).run owners).run env).run before).IsTotalQueryBound 8193 := by
  unfold openingCellH
  apply (bm_bind_cost _ _ 0 8193
    (fun current environment state => bm_base_cost _ 0
      (fun observed => lift_observed_cost _ 0 (fun word => by trivial) observed)
      current environment state) _ owners env before).mono (by omega)
  intro rootHandle current environment reached
  split
  · trivial
  · apply bm_bind_cost _ _ 1 8192
      (fun afterOwners afterEnv state => bm_base_cost _ 1
        (fun observed => lift_observed_cost _ 1
          (fun word => birth_in_word_budget setup.source true rootHandle word) observed)
        afterOwners afterEnv state) _ current environment reached
    intro born afterOwners afterEnv finalWord
    cases born with
    | none => trivial
    | some value =>
      rcases value with ⟨kernel, material⟩
      apply continue_open_budget kernel _ 8192 _ afterOwners afterEnv finalWord
      intro advanced ownersNow envNow state
      apply continue_open_budget _ _ 8192 _ ownersNow envNow state
      intro transcript ownersLast envLast reachedLast
      exact bm_program_cost (beaconRecordsH setup wire) _ 2 4096
        (commitment_open_queries ready _ transcript)
        (fun query localOwners localEnv current => beacon_record_cost setup wire query localOwners localEnv current)
        ownersLast envLast reachedLast

/-- Actual ratchet admission keeps every rejected phase and the same reached cell continuation. -/
theorem opening_kdf_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (pending : registration.BeaconRecordKdf)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((openingKdfH setup wire ready pending).run owners).run env).run before).IsTotalQueryBound 12289 := by
  unfold openingKdfH
  apply continue_open_budget _ _ 12289 _ owners env before
  intro request current environment reached
  apply bm_bind_cost _ _ 4096 8193
    (fun localOwners localEnv state => beacon_record_cost setup wire (.ratchetKdf request) localOwners localEnv state)
    _ current environment reached
  intro reply afterOwners afterEnv finalWord
  apply continue_open_result_budget _ _ 8193 _ afterOwners afterEnv finalWord
  intro phase ownersNow envNow state
  cases phase with
  | CommitmentRequested committed => exact opening_cell_cost setup wire ready committed ownersNow envNow state
  | KdfRequested pending | AeadRequested pending => trivial

/-- Four conservative record-callback allowances and one actual chain step bound complete initial opening. -/
def openingCost : Nat := 4 * 4096 + 1

/-- The actual initial request/frame gates and BOTH opaque chains are bounded at every complete state. -/
theorem opening_initial_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((openingInitialH setup wire ready).run owners).run env).run before).IsTotalQueryBound openingCost := by
  unfold openingInitialH
  apply continue_open_budget _ _ openingCost _ owners env before
  intro initial current environment reached
  apply continue_open_budget _ _ openingCost _ current environment reached
  intro request afterOwners afterEnv finalWord
  apply bm_bind_cost _ _ 4096 12289
    (fun localOwners localEnv state => beacon_record_cost setup wire (.initialKdf request) localOwners localEnv state)
    _ afterOwners afterEnv finalWord
  intro reply ownersNow envNow state
  apply continue_open_result_budget _ _ 12289 _ ownersNow envNow state
  intro phase ownersLast envLast reachedLast
  cases phase with
  | KdfRequested pending => exact opening_kdf_cost setup wire ready pending ownersLast envLast reachedLast
  | CommitmentRequested pending | AeadRequested pending => trivial

/-- Opening plus the original installation-or-abort path has one public all-state allowance. -/
def finishPostCost : Nat := openingCost + 64

/-- Every actual agreement result follows the same opening/install or real physical rejection path. -/
theorem finish_post_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((beaconPostH setup wire index owner ready).run owners).run env).run before).IsTotalQueryBound finishPostCost := by
  cases ready with
  | fail error | div => exact (beacon_rejected_cost owner _ owners env before).mono (by decide)
  | ok value => cases value with
    | none => exact (beacon_rejected_cost owner _ owners env before).mono (by decide)
    | some value =>
      unfold beaconPostH
      apply bm_bind_cost _ _ openingCost 64
        (fun current environment state => opening_initial_cost setup wire value current environment state)
        _ owners env before
      intro opened current environment reached
      cases opened with
      | fail error | div => exact beacon_rejected_cost owner _ current environment reached
      | ok result => cases result with
        | Err aborted => exact beacon_rejected_cost owner _ current environment reached
        | Ok completed => exact beacon_install_cost index owner completed current environment reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.opening_cell_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.opening_cell_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.opening_kdf_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.opening_kdf_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.openingCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.openingCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.opening_initial_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.opening_initial_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finishPostCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finishPostCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_post_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_post_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.opening_cell_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.birth_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bm_program_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_record_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.opening_kdf_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.opening_cell_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_record_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.opening_initial_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.opening_kdf_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_record_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_post_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.opening_initial_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_install_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_rejected_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.opening_initial_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_post_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]
