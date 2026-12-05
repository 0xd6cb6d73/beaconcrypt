-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenancePrepareObservation
/-! The exact first-opening and post-agreement stages retain root observations through every record, cell, installation, rejection, failure and divergence branch. They never reconstruct provenance from bytes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

theorem obs_continue {Value : Type} (action : RustM Value)
    (next : Value → BM (n := n) (source := source) (P := P) (KemSK := KemSK) OpenResultH)
    (stable : ∀ value, ObsStable (next value)) : ObsStable (continueOpenH action next) := by
  cases action with
  | fail error | div => exact obs_pure _
  | ok value => exact stable value

theorem obs_continue_result {Value : Type} (action : RustM (core.result.Result Value pqxdh.BeaconAborted))
    (next : Value → BM (n := n) (source := source) (P := P) (KemSK := KemSK) OpenResultH)
    (stable : ∀ value, ObsStable (next value)) : ObsStable (continueOpenResultH action next) := by
  cases action with
  | fail error | div => exact obs_pure _
  | ok answer =>
      cases answer with
      | Err aborted => exact obs_pure _
      | Ok value => exact stable value

variable {I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)

theorem opening_cell_stable (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (committed : registration.BeaconRecordCommitment) :
    ObsStable (openingCellH (n := n) (source := source) (P := P) setup wire ready committed) := by
  unfold openingCellH
  apply obs_bind _ _ (base_lift_stable _)
  intro handle
  cases initialChainsH setup.source handle with
  | none => exact obs_pure _
  | some pair =>
      rcases pair with ⟨first, second⟩
      apply obs_bind _ _ (base_lift_stable _)
      intro born
      cases born with
      | none => exact obs_pure _
      | some pair =>
          rcases pair with ⟨kernel, material⟩
          apply obs_continue
          intro advanced
          apply obs_continue
          intro transcript
          exact obs_records_program setup wire _

theorem opening_kdf_stable (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (pending : registration.BeaconRecordKdf) :
    ObsStable (openingKdfH (n := n) (source := source) (P := P) setup wire ready pending) := by
  unfold openingKdfH
  apply obs_continue
  intro request
  apply obs_bind _ _ (frontend_observed_stable _ _)
  intro reply
  apply obs_continue_result
  intro phase
  cases phase with
  | KdfRequested later | AeadRequested later => exact obs_pure _
  | CommitmentRequested committed => exact opening_cell_stable setup wire ready committed

theorem opening_initial_stable (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) :
    ObsStable (openingInitialH (n := n) (source := source) (P := P) setup wire ready) := by
  unfold openingInitialH
  apply obs_continue
  intro initial
  apply obs_continue
  intro request
  apply obs_bind _ _ (frontend_observed_stable _ _)
  intro reply
  apply obs_continue_result
  intro phase
  cases phase with
  | CommitmentRequested committed | AeadRequested later => exact obs_pure _
  | KdfRequested pending => exact opening_kdf_stable setup wire ready pending

theorem beacon_install_stable (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed KernelH) :
    ObsStable (beaconInstallH (n := n) (P := P) (KemSK := KemSK) index owner completed) := by
  unfold beaconInstallH
  cases copied : CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | fail error | div => exact obs_pure _
  | ok copied =>
      apply obs_bind _ _ (base_lift_stable _)
      intro installed
      cases installed with
      | false => exact beacon_rejected_stable owner _
      | true => exact obs_bind _ _ (frontend_observed_stable _ _) (fun _ => obs_pure _)

/-- Every actual post-agreement branch copies root observations through opening, abort and installation. -/
theorem beacon_post_stable (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) :
    ObsStable (beaconPostH (n := n) (P := P) setup wire index owner ready) := by
  cases ready with
  | fail error | div => exact beacon_rejected_stable owner _
  | ok value =>
      cases value with
      | none => exact beacon_rejected_stable owner _
      | some ready =>
          unfold beaconPostH
          apply obs_bind _ _ (opening_initial_stable setup wire ready)
          intro opened
          cases opened with
          | fail error | div => exact beacon_rejected_stable owner _
          | ok answer =>
              cases answer with
              | Err aborted => exact beacon_rejected_stable owner _
              | Ok completed => exact beacon_install_stable index owner completed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.obs_continue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.obs_continue
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.obs_continue_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.obs_continue_result

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.opening_cell_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.opening_cell_stable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.opening_kdf_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.opening_kdf_stable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.opening_initial_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.opening_initial_stable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_install_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_install_stable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_post_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_post_stable
