-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBuildService
/-! Original typed resumes retain the same context, associated data, sender and complete LE64 header through the actual charged schedule and dynamic service. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- Original typed resumes fix associated data, sender and all eight header bytes. -/
theorem initial_pending_context_fields (initial : RegistrationBoundKeySchedule.PublicInitial)
    (kernel : KernelH) (material : RatchetMaterial) :
    ∃ pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH,
      initialPendingH initial (.ok kernel, material) = .ok (.Ok pending) ∧
      pending.state = ⟨initial.candidate, initial.binding, initial.application⟩ ∧
      pending.kernel = kernel ∧ pending.material = material ∧
      pending.context.plaintext = initial.application ∧ pending.context.encoding = .Raw ∧
      pending.sequence.val = 1 ∧ pending.context.associated_data = initial.binding.associated_data ∧
      pending.context.sender_kid = initial.candidate.server_identity_key_id ∧
      ∃ header, pending.context.prefix = .Some header ∧
        PqxdhRefinement.absBytes header = Pqxdh.LE64 initial.candidate.key_id.val := by
  let zero : PqxdhSecretInputKdf.RootOutput := List.Vector.replicate 32 0
  let output : PqxdhFullSecretInputKdf.FullOutput := List.Vector.replicate 76 0
  obtain ⟨_initialKernel, bound, next, _kernelRun, _boundRun, boundBytes, resumed,
      state, _entry, context, sequence, _requested, _input, _info⟩ :=
    BeaconcryptCore.Refinement.RegistrationRecords.server_kdf_prefix_refines
      (RegistrationBoundKeySchedule.restore initial) (RawCtxSelectedInitialConstructor.response64 (zero ++ zero))
  obtain ⟨finished, finishedRun, finishedState, finishedContext, finishedSequence, _control⟩ :=
    BeaconcryptCore.Refinement.RegistrationRecords.server_step_kdf_refines next
      (RawCtxKdfRequestTable.fullResponse output)
  let pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH :=
    { RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.project (fun _ => kernel) finished with
      material := material }
  refine ⟨pending, ?_, finishedState.trans state, rfl, rfl, ?_, ?_, ?_, ?_, ?_, bound.bytes, ?_, boundBytes⟩
  · rw [initial_pending_responses initial _ zero zero output]
    simp only [RegistrationSeedErasure.selected, resumed, bind_tc_ok, finishedRun]
    rfl
  · change finished.pending.seal.context.plaintext = initial.application
    rw [finishedContext, context]
    rfl
  · change finished.pending.seal.context.encoding = .Raw
    rw [finishedContext, context]
    rfl
  · change finished.pending.seal.sequence.val = 1
    rw [finishedSequence]
    exact sequence
  · change finished.pending.seal.context.associated_data = initial.binding.associated_data
    rw [finishedContext, context]
    rfl
  · change finished.pending.seal.context.sender_kid = initial.candidate.server_identity_key_id
    rw [finishedContext, context]
    rfl
  · change finished.pending.seal.context.prefix = .Some bound.bytes
    rw [finishedContext, context]
    rfl


/-- The actual selected schedule retains the same context at its complete charged poststate. -/
theorem control_server_schedule_context_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (direction : Direction) (stop : Direction → Nat)
    (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.Request)
    (before : StateH n source P KemSK) (rooted : before.1.1.roots request.1 = .root) :
    ∃ pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH,
      simulateQ (CellService.impl crypto (controlWorld direction) stop + CellService.coins)
        ((serverScheduleH crypto request).run before) =
        pure (.ok (.Ok pending), buildScheduleAfter before) ∧
      pending.state = ⟨request.2.candidate, request.2.binding, request.2.application⟩ ∧
      pending.kernel.control.send_sequence = 1#u64 ∧ pending.kernel.control.receive_sequence = 0#u64 ∧
      pending.kernel.send_chain = (.serverToBeacon, .lineage 1) ∧
      pending.kernel.receive_chain = (.beaconToServer, .lineage 0) ∧
      pending.material = RawCtxFreshChainCut.concreteMaterial (PqxdhOrderedChainHybrids.material (controlCell 1)) ∧
      pending.context.plaintext = request.2.application ∧ pending.context.encoding = .Raw ∧
      pending.sequence.val = 1 ∧ pending.context.associated_data = request.2.binding.associated_data ∧
      pending.context.sender_kid = request.2.candidate.server_identity_key_id ∧
      ∃ header, pending.context.prefix = .Some header ∧
        PqxdhRefinement.absBytes header = Pqxdh.LE64 request.2.candidate.key_id.val := by
  obtain ⟨kernel, born, sendSequence, receiveSequence, sending, receiving⟩ :=
    post_birth_server_fields (.serverToBeacon, .lineage 1) (.beaconToServer, .lineage 0)
  obtain ⟨pending, prepared, state, represented, material, plaintext, encoding, sequence, ad, sender, header, prefixed, headerBytes⟩ :=
    initial_pending_context_fields request.2 kernel
      (RawCtxFreshChainCut.concreteMaterial (PqxdhOrderedChainHybrids.material (controlCell 1)))
  have first : RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt crypto
      ((controlWorld direction).start .serverToBeacon) ((controlWorld direction).cells .serverToBeacon) 0 =
      controlCell 1 := by
    cases direction <;> simp [controlWorld, RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt]
  refine ⟨pending, ?_, state, ?_, ?_, ?_, ?_, material, plaintext, encoding, sequence, ad, sender, header, prefixed, headerBytes⟩
  · rw [server_schedule_root_run crypto (controlWorld direction) stop request before rooted, first, born, prepared]
  · rw [represented]; exact sendSequence
  · rw [represented]; exact receiveSequence
  · rw [represented]; exact sending
  · rw [represented]; exact receiving

section General
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)

/-- The original dynamic service receives the same context after the actual schedule. -/
theorem build_service_control_context_run
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (current : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : StateH n source P KemSK)
    (rooted : before.1.1.roots reference = .root) :
    ∃ pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH,
      simulateQ (CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins)
        ((buildServiceH cfg.setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
          cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer current reference initial).run before) =
        simulateQ (CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins)
          ((completionWorkH cfg current pending).run (buildScheduleAfter before)) ∧
      pending.state = ⟨initial.candidate, initial.binding, initial.application⟩ ∧
      pending.kernel.control.send_sequence = 1#u64 ∧ pending.kernel.control.receive_sequence = 0#u64 ∧
      pending.kernel.send_chain = (.serverToBeacon, .lineage 1) ∧
      pending.kernel.receive_chain = (.beaconToServer, .lineage 0) ∧
      pending.material = RawCtxFreshChainCut.concreteMaterial (PqxdhOrderedChainHybrids.material (controlCell 1)) ∧
      pending.context.plaintext = initial.application ∧ pending.context.encoding = .Raw ∧
      pending.sequence.val = 1 ∧ pending.context.associated_data = initial.binding.associated_data ∧
      pending.context.sender_kid = initial.candidate.server_identity_key_id ∧
      ∃ header, pending.context.prefix = .Some header ∧
        PqxdhRefinement.absBytes header = Pqxdh.LE64 initial.candidate.key_id.val := by
  obtain ⟨pending, scheduled, fields⟩ := control_server_schedule_context_run cfg.setup.source direction stop
    (reference, initial) before rooted
  refine ⟨pending, ?_, fields⟩
  rw [build_service_bind_run, scheduled, pure_bind]
  rfl

end General
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.initial_pending_context_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.initial_pending_context_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_server_schedule_context_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_server_schedule_context_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_service_control_context_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_service_control_context_run
