-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconInstallFrames
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconOpeningCellSource
/-! The actual first-opening controller preserves the private root-reference frame through all callback, parse, cell, transcript and rejection branches. Local owners and journals stay separate until their final commit. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I Value Next : Type} {base : OracleSpec I}

private def BeaconFrame (work : BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value) : Prop :=
  ∀ owners environment before result,
    result ∈ support ((((work.run owners).run environment).run before)) → ReferenceFrame before.2 result.2.2

private theorem frame_pure (value : Value) : BeaconFrame (pure value : BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value) := by
  intro owners environment before result supported
  simp only [StateT.run_pure, mem_support_pure_iff] at supported
  exact supported.symm ▸ referenceFrame_refl before.2

private theorem frame_bind
    (work : BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (next : Value → BM (n := n) (source := source) (P := P) (KemSK := KemSK) Next)
    (firstFrame : BeaconFrame work) (nextFrame : ∀ value, BeaconFrame (next value)) : BeaconFrame (work >>= next) := by
  intro owners environment before result supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, first, rest⟩ := supported
  exact referenceFrame_trans before.2 actual.2.2 result.2.2
    (firstFrame owners environment before actual first)
    (nextFrame actual.1.1.1 actual.1.1.2 actual.1.2 actual.2 result rest)

private theorem frame_reference (reference : RegistrationNativeSecretWord.Key) :
    BeaconFrame (beaconBaseH (liftObservedH (referenceHandleH reference)) :
      BM (n := n) (source := source) (P := P) (KemSK := KemSK) Handle) := by
  intro owners environment before result supported
  simp only [beacon_reference_run, mem_support_pure_iff] at supported
  exact supported.symm ▸ referenceFrame_refl before.2

private theorem frame_cell (work : OracleComp CellSpec Value) :
    BeaconFrame (beaconBaseH (liftObservedH (StateT.lift work)) :
      BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value) := by
  intro owners environment before result supported
  simp only [beacon_cell_lift_run, support_map] at supported
  obtain ⟨value, _, rfl⟩ := supported
  exact referenceFrame_refl before.2

private theorem frame_record (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationRecordPrimitives.Request) :
    BeaconFrame (beaconRecordsH setup wire query : BM (n := n) (source := source) (P := P) (KemSK := KemSK) _) := by
  intro owners environment before result supported
  exact frontend_frame _ _ owners environment before result supported

private theorem frame_records (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (work : OracleComp RegistrationRecordPrimitives.Spec Value) :
    BeaconFrame (simulateQ (beaconRecordsH setup wire) work : BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact frame_pure value
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact frame_bind _ _ (frame_record setup wire query) ih

private theorem frame_continue (action : RustM Value)
    (next : Value → BM (n := n) (source := source) (P := P) (KemSK := KemSK) OpenResultH)
    (framed : ∀ value, BeaconFrame (next value)) : BeaconFrame (continueOpenH action next) := by
  cases action with
  | fail error => exact frame_pure _
  | div => exact frame_pure _
  | ok value => exact framed value

private theorem frame_continue_result (action : RustM (core.result.Result Value pqxdh.BeaconAborted))
    (next : Value → BM (n := n) (source := source) (P := P) (KemSK := KemSK) OpenResultH)
    (framed : ∀ value, BeaconFrame (next value)) : BeaconFrame (continueOpenResultH action next) := by
  cases action with
  | fail error => exact frame_pure _
  | div => exact frame_pure _
  | ok result =>
    cases result with
    | Err aborted => exact frame_pure _
    | Ok value => exact framed value

theorem opening_cell_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (committed : registration.BeaconRecordCommitment)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((OpenResultH × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((((openingCellH setup wire ready committed).run owners).run environment).run before)) :
    ReferenceFrame before.2 result.2.2 := by
  have framed : BeaconFrame (openingCellH (n := n) (source := source) (P := P) setup wire ready committed) := by
    unfold openingCellH
    apply frame_bind _ _ (frame_reference _)
    intro handle
    cases initialChainsH setup.source handle with
    | none => exact frame_pure _
    | some pair =>
      rcases pair with ⟨first, second⟩
      apply frame_bind _ _ (frame_cell _)
      intro born
      cases born with
      | none => exact frame_pure _
      | some pair =>
        rcases pair with ⟨kernel, material⟩
        apply frame_continue
        intro advanced
        apply frame_continue
        intro transcript
        exact frame_records setup wire _
  exact framed owners environment before result supported

theorem opening_kdf_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (pending : registration.BeaconRecordKdf)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((OpenResultH × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((((openingKdfH setup wire ready pending).run owners).run environment).run before)) :
    ReferenceFrame before.2 result.2.2 := by
  have framed : BeaconFrame (openingKdfH (n := n) (source := source) (P := P) setup wire ready pending) := by
    unfold openingKdfH
    apply frame_continue
    intro request
    apply frame_bind _ _ (frame_record setup wire _)
    intro reply
    apply frame_continue_result
    intro phase
    cases phase with
    | KdfRequested later | AeadRequested later => exact frame_pure _
    | CommitmentRequested committed => exact opening_cell_frame setup wire ready committed
  exact framed owners environment before result supported

theorem opening_initial_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((OpenResultH × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((((openingInitialH setup wire ready).run owners).run environment).run before)) :
    ReferenceFrame before.2 result.2.2 := by
  have framed : BeaconFrame (openingInitialH (n := n) (source := source) (P := P) setup wire ready) := by
    unfold openingInitialH
    apply frame_continue
    intro initial
    apply frame_continue
    intro request
    apply frame_bind _ _ (frame_record setup wire _)
    intro reply
    apply frame_continue_result
    intro phase
    cases phase with
    | CommitmentRequested committed | AeadRequested later => exact frame_pure _
    | KdfRequested pending => exact opening_kdf_frame setup wire ready pending
  exact framed owners environment before result supported

/-- The complete actual post-agreement stage retains all private references through abort, opening and installation. -/
theorem beacon_post_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (publicIndex : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((((beaconPostH setup wire publicIndex owner ready).run owners).run environment).run before)) :
    ReferenceFrame before.2 result.2.2 := by
  have rejected (reply : RustM (Option Pqxdh.Bytes)) :
      BeaconFrame (beaconRejectedH (n := n) (P := P) (KemSK := KemSK) owner reply) :=
    beacon_rejected_frame owner reply
  have framed : BeaconFrame (beaconPostH (n := n) (P := P) setup wire publicIndex owner ready) := by
    cases ready with
    | fail error => exact rejected _
    | div => exact rejected _
    | ok value =>
      cases value with
      | none => exact rejected _
      | some ready =>
        unfold beaconPostH
        apply frame_bind _ _ (opening_initial_frame setup wire ready)
        intro opened
        cases opened with
        | fail error => exact rejected _
        | div => exact rejected _
        | ok answer =>
          cases answer with
          | Err aborted => exact rejected _
          | Ok completed => exact beacon_install_frame publicIndex owner completed
  exact framed owners environment before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_cell_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_cell_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_kdf_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_kdf_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_initial_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_initial_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_post_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_post_frame
