-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCachedBeaconOpening
/-! Actual successful opening and physical readiness compose with the original application copy, charged installation, delayed local phase update and full saved-owner Finish client. Every support witness retains its actual reached state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
private abbrev ObservedState := List (Option CellService.Handle) × StateH n source P KemSK
private abbrev BodyResult (Value : Type) := ((Value × RegistrationNativeBeaconFrontend.State source) × EnvH) × ObservedState (n := n) (source := source) (P := P) (KemSK := KemSK)

/-- The actual copy/install/phase computation has a supported full result and changes the exact physical slot after its original administrative charge. -/
theorem beacon_install_ready_supported (cells : QueryImpl CellSpec ProbComp)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed KernelH)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : ObservedState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (ready : (physicalRosterH before.2)[owner.worldOwner]? = some (.inactive .initSent)) :
    ∃ result : BodyResult (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (Option Pqxdh.Bytes)),
      result ∈ support (simulateQ cells ((((beaconInstallH index owner completed).run owners).run environment).run before)) ∧
      result.1.1.1 = .ok (some (TranscriptAuthParts.absSlice completed.application)) ∧
      physicalRosterH result.2.2 = (physicalRosterH before.2).set owner.worldOwner (.established
        ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ completed.kernel) := by
  let shell : PqxdhRecordLiftInterface.BeaconShell :=
    ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
  let entered := chargeKindH .administrative before.2.1.1.server.world.world
  let installed := {entered with owners := entered.owners.set owner.worldOwner (.established shell completed.kernel)}
  let reached : StateH n source P KemSK :=
    ((maskNativeH {before.2.1.1 with server := {before.2.1.1.server with
      world := {before.2.1.1.server.world with world := installed}}}, before.2.1.2), before.2.2)
  let published := match owners[index]? with
    | none => owners
    | some current => owners.set index {current with phase := .established ⟨completed.control, completed.binding, completed.application⟩}
  refine ⟨(((.ok (some (TranscriptAuthParts.absSlice completed.application)), published), environment),
    (before.1, reached)), ?_, rfl, rfl⟩
  rw [beacon_install_ready_run index owner completed owners environment before ready, simulateQ_pure]
  simp only [mem_support_pure_iff]
  rfl


/-- The same supported opening supplies the original post client's installation at its actual reached state; the original physical slot receives exactly that opened kernel. -/
theorem beacon_post_ready_supported {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (cells : QueryImpl CellSpec ProbComp) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed KernelH)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : ObservedState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (opened : BodyResult (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM (core.result.Result (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed KernelH) pqxdh.BeaconAborted)))
    (supported : opened ∈ support (simulateQ cells
      ((((openingInitialH setup wire ready).run owners).run environment).run before)))
    (returned : opened.1.1.1 = .ok (.Ok completed))
    (roster : physicalRosterH opened.2.2 = physicalRosterH before.2)
    (physical : (physicalRosterH before.2)[owner.worldOwner]? = some (.inactive .initSent)) :
    ∃ result : BodyResult (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (Option Pqxdh.Bytes)),
      result ∈ support (simulateQ cells
        ((((beaconPostH setup wire index owner (.ok (some ready))).run owners).run environment).run before)) ∧
      result.1.1.1 = .ok (some (TranscriptAuthParts.absSlice completed.application)) ∧
      physicalRosterH result.2.2 = (physicalRosterH before.2).set owner.worldOwner (.established
        ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ completed.kernel) := by
  obtain ⟨result, installed, reply, changed⟩ := beacon_install_ready_supported cells index owner completed
    opened.1.1.2 opened.1.2 opened.2 (by rw [roster]; exact physical)
  refine ⟨result, ?_, reply, changed.trans (congrArg (fun value => value.set owner.worldOwner (.established
    ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ completed.kernel)) roster)⟩
  simp only [beaconPostH, StateT.run_bind, simulateQ_bind, mem_support_bind_iff]
  refine ⟨opened, supported, ?_⟩
  rw [returned]
  exact installed


/-- Actual preparation, original Entry and post support compose in their original sequential full states to the literal complete Finish client. Local supported inputs will be discharged by the same physical prefix. -/
theorem beacon_finish_client_joint_supported {I E : Type} {base : OracleSpec I}
    [AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P KemSK E base) (cells : QueryImpl CellSpec ProbComp)
    (rootIndex index : Nat) (exposed : Bool) (wire : RegistrationNativeWire.Wire)
    (packet : Option registration.ResponsePacket)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (word : RegistrationNativeSecretWord.Word)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : ObservedState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (prepared : BodyResult (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared source))
    (entry : BodyResult (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome))
    (result : BodyResult (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (Option Pqxdh.Bytes)))
    (preparation : prepared ∈ support (simulateQ cells
      ((((prepareFinishH cfg.setup index packet).run owners).run environment).run before)))
    (preparedReply : prepared.1.1.1 = .authenticated owner oneTime authenticated)
    (agreement : entry ∈ support (simulateQ cells
      ((((simulateQ (beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime rootIndex)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run
          prepared.1.1.2).run prepared.1.2).run prepared.2)))
    (entryReply : entry.1.1.1 = .ok (.completed word (.beacon ready)))
    (post : result ∈ support (simulateQ cells
      ((((beaconPostH cfg.setup wire index owner (.ok (some ready))).run entry.1.1.2).run entry.1.2).run entry.2))) :
    result ∈ support (simulateQ cells
      ((((simulateQ (finishHandlerH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed wire rootIndex index packet)
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run owners).run environment).run before)) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_finish_body_actual cfg rootIndex exposed wire index packet]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconFinishBodyH,
    StateT.run_bind, simulateQ_bind, mem_support_bind_iff]
  refine ⟨prepared, preparation, ?_⟩
  rw [preparedReply]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconClientBodyH,
    StateT.run_bind, simulateQ_bind, mem_support_bind_iff]
  refine ⟨entry, agreement, ?_⟩
  rw [entryReply]
  exact post


/-- The complete public Finish packs actual observations and rejoins returned local fields onto the SAME reached persistent state, retaining both original masks. -/
theorem finish_h_client_run {I E : Type} {base : OracleSpec I}
    [AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P KemSK E base) (rootIndex index : Nat) (exposed : Bool)
    (wire : RegistrationNativeWire.Wire) (packet : Option registration.ResponsePacket)
    (before : StateH n source P KemSK) :
    (finishH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed wire rootIndex index packet).run before =
      (fun actual => ((actual.1.1.1, actual.2.1),
        RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH actual.1.1.2 actual.1.2 actual.2.2)) <$>
        ((((simulateQ (finishHandlerH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed wire rootIndex index packet)
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run
            (maskNativeH before.1.1).beacons).run (envPartH (maskNativeH before.1.1).server.world)).run
              ([], ((maskNativeH before.1.1, before.1.2), before.2))) := by
  unfold finishH runObservedH finishObservedH
  change (fun value => ((value.1, value.2.1), value.2.2)) <$>
    (beaconObservedWorkH (simulateQ
      (finishHandlerH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed wire rootIndex index packet)
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client)).run ([], before) = _
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_observed_work_run]
  simp only [Functor.map_map]


/-- Any supported full body result produces its actual packed reply/observations and SAME reached-state rejoin in public H Finish. -/
theorem finish_h_client_supported {I E : Type} {base : OracleSpec I}
    [AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P KemSK E base) (cells : QueryImpl CellSpec ProbComp)
    (rootIndex index : Nat) (exposed : Bool) (wire : RegistrationNativeWire.Wire)
    (packet : Option registration.ResponsePacket) (before : StateH n source P KemSK)
    (result : BodyResult (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (Option Pqxdh.Bytes)))
    (supported : result ∈ support (simulateQ cells
      ((((simulateQ (finishHandlerH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed wire rootIndex index packet)
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run
          (maskNativeH before.1.1).beacons).run (envPartH (maskNativeH before.1.1).server.world)).run
            ([], ((maskNativeH before.1.1, before.1.2), before.2))))) :
    ((result.1.1.1, result.2.1),
      RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH result.1.1.2 result.1.2 result.2.2) ∈
      support (simulateQ cells
        ((finishH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed wire rootIndex index packet).run before)) := by
  rw [finish_h_client_run, simulateQ_map, support_map]
  exact ⟨result, supported, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_install_ready_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_install_ready_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_post_ready_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_post_ready_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_finish_client_joint_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_finish_client_joint_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_h_client_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_h_client_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_h_client_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_h_client_supported
