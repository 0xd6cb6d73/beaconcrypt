-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBeaconMetadata
/-! All actual root-reference Finish stages preserve immutable local Owner fields and commit the SAME returned metadata onto the fresh reached persistent state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativeOwnerFields (metadata)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}

private theorem metadata_continue {Value : Type} (cells : QueryImpl CellSpec ProbComp) (action : RustM Value)
    (next : Value → BM (n := n) (source := source) (P := P) (KemSK := KemSK) OpenResultH)
    (framed : ∀ value, OwnerMetadataFrame cells (next value)) : OwnerMetadataFrame cells (continueOpenH action next) := by
  cases action with
  | fail error | div => exact metadata_pure cells _
  | ok value => exact framed value

private theorem metadata_continue_result {Value : Type} (cells : QueryImpl CellSpec ProbComp)
    (action : RustM (core.result.Result Value pqxdh.BeaconAborted))
    (next : Value → BM (n := n) (source := source) (P := P) (KemSK := KemSK) OpenResultH)
    (framed : ∀ value, OwnerMetadataFrame cells (next value)) : OwnerMetadataFrame cells (continueOpenResultH action next) := by
  cases action with
  | fail error | div => exact metadata_pure cells _
  | ok result => cases result with
    | Err aborted => exact metadata_pure cells _
    | Ok value => exact framed value

/-- Original root/cell/one-step/commitment opening preserves every ordered immutable owner field. -/
theorem metadata_opening_cell (cells : QueryImpl CellSpec ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (committed : registration.BeaconRecordCommitment) :
    OwnerMetadataFrame cells (openingCellH (n := n) (source := source) (P := P) setup wire ready committed) := by
  unfold openingCellH
  apply metadata_bind cells _ _ (metadata_base cells _)
  intro handle
  cases initialChainsH setup.source handle with
  | none => exact metadata_pure cells _
  | some pair =>
    rcases pair with ⟨first, second⟩
    apply metadata_bind cells _ _ (metadata_base cells _)
    intro born
    cases born with
    | none => exact metadata_pure cells _
    | some pair =>
      rcases pair with ⟨kernel, material⟩
      apply metadata_continue cells
      intro advanced
      apply metadata_continue cells
      intro transcript
      exact metadata_simulate cells _ (metadata_record cells setup wire) _

/-- Actual ratchet-KDF opening keeps immutable metadata through every request and resume branch. -/
theorem metadata_opening_kdf (cells : QueryImpl CellSpec ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (pending : registration.BeaconRecordKdf) :
    OwnerMetadataFrame cells (openingKdfH (n := n) (source := source) (P := P) setup wire ready pending) := by
  unfold openingKdfH
  apply metadata_continue cells
  intro request
  apply metadata_bind cells _ _ (metadata_record cells setup wire _)
  intro reply
  apply metadata_continue_result cells
  intro phase
  cases phase with
  | KdfRequested later | AeadRequested later => exact metadata_pure cells _
  | CommitmentRequested committed => exact metadata_opening_cell cells setup wire ready committed

/-- Complete initial opening retains metadata while its real record effects and detached markers remain actual. -/
theorem metadata_opening_initial (cells : QueryImpl CellSpec ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) :
    OwnerMetadataFrame cells (openingInitialH (n := n) (source := source) (P := P) setup wire ready) := by
  unfold openingInitialH
  apply metadata_continue cells
  intro initial
  apply metadata_continue cells
  intro request
  apply metadata_bind cells _ _ (metadata_record cells setup wire _)
  intro reply
  apply metadata_continue_result cells
  intro phase
  cases phase with
  | CommitmentRequested committed | AeadRequested later => exact metadata_pure cells _
  | KdfRequested pending => exact metadata_opening_kdf cells setup wire ready pending

/-- Original application copy, actual installation, current-owner phase and abort branches retain metadata on every outcome. -/
theorem metadata_install (cells : QueryImpl CellSpec ProbComp) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed KernelH) :
    OwnerMetadataFrame cells (beaconInstallH (n := n) (P := P) (KemSK := KemSK) index owner completed) := by
  unfold beaconInstallH
  cases CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | fail error | div => exact metadata_pure cells _
  | ok copied =>
    apply metadata_bind cells _ _ (metadata_base cells _)
    intro installed
    cases installed with
    | false => exact metadata_rejected cells owner _
    | true => exact metadata_bind cells _ _ (metadata_phase cells index _) (fun _ => metadata_pure cells _)

/-- Every post-agreement reply follows the original opening/install or abort with identical immutable metadata. -/
theorem metadata_post (cells : QueryImpl CellSpec ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) :
    OwnerMetadataFrame cells (beaconPostH (n := n) (P := P) setup wire index owner ready) := by
  cases ready with
  | fail error | div => exact metadata_rejected cells owner _
  | ok optional => cases optional with
    | none => exact metadata_rejected cells owner _
    | some value =>
      unfold beaconPostH
      apply metadata_bind cells _ _ (metadata_opening_initial cells setup wire value)
      intro opened
      cases opened with
      | fail error | div => exact metadata_rejected cells owner _
      | ok answer => cases answer with
        | Err aborted => exact metadata_rejected cells owner _
        | Ok completed => exact metadata_install cells index owner completed

/-- The pure stored-phase write-back changes only the current owner's phase, so it keeps every immutable coordinate. -/
private theorem metadata_restored {Value : Type} (cells : QueryImpl CellSpec ProbComp) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : Value) :
    OwnerMetadataFrame cells (beaconRestoredH (n := n) (P := P) (KemSK := KemSK) index owner reply) := by
  intro owners environment before result supported
  rw [beacon_restored_run, simulateQ_pure, mem_support_pure_iff] at supported
  subst result
  cases found : owners[index]? with
  | none => rfl
  | some current =>
    simp only [List.map_set]
    have same : metadata {current with phase := owner.phase} = metadata current := rfl
    rw [same]
    have mapped : (owners.map metadata)[index]? = some (metadata current) := by simp [found]
    obtain ⟨below, selected⟩ := List.getElem?_eq_some_iff.mp mapped
    rw [← selected]
    exact List.set_getElem_self below

/-- Every authentication result preserves metadata, including actual physical rejection and the pure stored-phase write-back. -/
theorem metadata_prepare_choice (cells : QueryImpl CellSpec ProbComp) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    OwnerMetadataFrame cells (prepareChoiceH (n := n) (P := P) (KemSK := KemSK) index owner oneTime reply) := by
  cases reply with
  | fail error | div => exact metadata_map cells _ _ (metadata_rejected cells owner _)
  | ok answer => cases answer with
    | Err failure => cases failure with
      | Rejected _ => exact metadata_map cells _ _ (metadata_restored cells index owner _)
      | Aborted _ => exact metadata_map cells _ _ (metadata_rejected cells owner _)
    | Ok authenticated => exact metadata_pure cells _

/-- Actual active response preparation keeps the original saved metadata without a success or phase premise. -/
theorem metadata_prepare_active (cells : QueryImpl CellSpec ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    OwnerMetadataFrame cells (prepareActiveH (n := n) (P := P) setup index owner oneTime pending aborted packet) := by
  unfold prepareActiveH
  exact metadata_bind cells _ _ (metadata_prepare_prefix cells setup index pending aborted packet)
    (metadata_prepare_choice cells index owner oneTime)

/-- Missing-owner, wrong-phase and all terminal branches retain immutable metadata internally. -/
theorem metadata_prepare_finish (cells : QueryImpl CellSpec ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) (packet : Option registration.ResponsePacket) :
    OwnerMetadataFrame cells (prepareFinishH (n := n) (source := source) (P := P) setup index packet) := by
  unfold prepareFinishH
  apply metadata_bind cells _ _ (metadata_get cells)
  intro owners
  cases owners[index]? with
  | none => exact metadata_pure cells _
  | some owner =>
    dsimp only
    cases owner.phase with
    | fresh | freshWithCoins scalar | established completed | aborted control => exact metadata_pure cells _
    | initSent pending oneTime =>
      dsimp only
      cases pending.aborted_state with
      | fail error | div => exact metadata_pure cells _
      | ok aborted => exact metadata_prepare_active cells setup index owner oneTime pending aborted packet

section Complete
variable (cells : QueryImpl CellSpec ProbComp) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable (exposed : Bool) (wire : RegistrationNativeWire.Wire) (rootIndex index : Nat)
variable (packet : Option registration.ResponsePacket)

private theorem metadata_finish_handler
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Domain) :
    OwnerMetadataFrame cells (finishHandlerH (n := n) (P := P)
      setup selected pairs publicKey challenge exposed wire rootIndex index packet query) := by
  rcases query with requested | ⟨owner, oneTime, query⟩
  · cases requested
    exact metadata_prepare_finish cells setup index packet
  · cases query with
    | inl query => exact metadata_driver cells setup selected pairs publicKey challenge exposed owner oneTime rootIndex query
    | inr ready => exact metadata_post cells setup wire index owner ready

/-- Every unchanged adaptive Finish program internally supplies all actual metadata callback invariants. -/
theorem metadata_finish_program {Value : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)) Value) :
    OwnerMetadataFrame cells (simulateQ (finishHandlerH (n := n) (P := P)
      setup selected pairs publicKey challenge exposed wire rootIndex index packet) work) :=
  metadata_simulate cells _ (metadata_finish_handler cells setup selected pairs publicKey challenge exposed wire rootIndex index packet) work

/-- Fresh observed Finish commits the SAME returned owner metadata onto the full actual reached persistent state. -/
theorem metadata_finish_observed
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : RustM (Option Pqxdh.Bytes) × (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((finishObservedH setup selected pairs publicKey challenge exposed wire rootIndex index packet).run before))) :
    result.2.2.1.1.beacons.map metadata = before.2.1.1.beacons.map metadata := by
  rw [finishObservedH, RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_observed_work_run,
    simulateQ_map] at supported
  obtain ⟨actual, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  have framed := metadata_finish_program cells setup selected pairs publicKey challenge exposed wire rootIndex index packet
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client
    (maskNativeH before.2.1.1).beacons (envPartH (maskNativeH before.2.1.1).server.world)
    (before.1, ((maskNativeH before.2.1.1, before.2.1.2), before.2.2)) actual called
  exact (congrArg (fun point => point.2.2.1.1.beacons.map metadata) same).trans framed

/-- Complete actual H Finish retains the ordered immutable local owners without freezing any genuine phase/history or persistent effects. -/
theorem metadata_finish_h
    (before : StateH n source P KemSK)
    (result : (RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((finishH setup selected pairs publicKey challenge exposed wire rootIndex index packet).run before))) :
    result.2.1.1.beacons.map metadata = before.1.1.beacons.map metadata := by
  simp only [finishH, runObservedH, StateT.run, simulateQ_map] at supported
  obtain ⟨actual, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact (congrArg (fun point => point.2.1.1.beacons.map metadata) same).trans
    (metadata_finish_observed cells setup selected pairs publicKey challenge exposed wire rootIndex index packet
      ([], before) actual called)

end Complete
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_opening_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_opening_cell

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_opening_kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_opening_kdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_opening_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_opening_initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_install

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_post

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_prepare_choice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_prepare_choice

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_prepare_active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_prepare_active

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_prepare_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_prepare_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_finish_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_finish_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_finish_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_finish_observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_finish_h' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_finish_h
