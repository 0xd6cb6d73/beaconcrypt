-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBuildInput
/-! Actual first-record service composition keeps the original directional schedule and dynamic completion suffix at the same reached state. The real World cell supplies birth material; suffix success must use the same constructor, public admission fields and current store rather than an assumed whole-service law. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
section General
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)

/-- This is the unchanged actual dynamic suffix with the configured typed Build codec and all original callbacks. -/
noncomputable def completionWorkH (current : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) :=
  RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
    (sealingH cfg.setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
      cfg.view cfg.failure cfg.allocation)
    (recordHashH cfg.setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire)) cfg.erased)
    (writeRecordH cfg.helper) (signingH cfg.credential) (encodeResponseH cfg.writer) installKernelH current pending

/-- The actual service runs the original schedule first and passes its complete reached state to the unchanged suffix or refusal branch. -/
theorem build_service_bind_run
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (current : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : StateH n source P KemSK) :
    simulateQ cells
      ((buildServiceH cfg.setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
        cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer current reference initial).run before) =
      (do
        let scheduled ← simulateQ cells ((serverScheduleH cfg.setup.source (reference, initial)).run before)
        simulateQ cells ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult
          scheduled.1 (completionWorkH cfg current)).run scheduled.2)) := by
  simp only [buildServiceH, RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.program,
    StateT.run_bind, simulateQ_bind]
  rfl

/-- Either prescribed control World runs the actual directional schedule before the same suffix, retaining every pending field and exact charged poststate. -/
theorem build_service_control_world_run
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
      pending.sequence.val = 1 ∧ ∃ header, pending.context.prefix = .Some header := by
  obtain ⟨pending, scheduled, fields⟩ := control_server_schedule_run cfg.setup.source direction stop
    (reference, initial) before rooted
  refine ⟨pending, ?_, fields⟩
  rw [build_service_bind_run, scheduled, pure_bind]
  rfl

end General
section Control
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable {n : Nat}

/-- The actual service derives suffix success from its own schedule and local admission fields, preserving the complete reached H result. -/
theorem control_build_service_success
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (owned : initial.credential = credential)
    (root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (current : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (descriptor : RegistrationBoundKeySchedule.PublicInitial)
    (one : descriptor.application.val.length = 1)
    (matching : descriptor.binding.server_pin.public_key = initial.credential.publicKey)
    (allocated : pqxdh.server_next_key_id current = .ok (.Ok descriptor.candidate.key_id))
    (nextId : descriptor.candidate.next_state.last_key_id = descriptor.candidate.key_id)
    (before : StateH n control Unit Unit) (selected : PqxdhRecordLiftWorld.Server)
    (found : (projW (controlRuntime initial prepared).setup.source root before).1.1.1.server.world.world.1.server = some selected)
    (vacant : selected.records.server.peers descriptor.candidate.key_id = none)
    (rooted : before.1.1.roots reference = .root)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × StateH n control Unit Unit) :
    let cfg := controlRuntime initial prepared
    result ∈ support (simulateQ (CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins)
      ((buildServiceH cfg.setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
        cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer current reference descriptor).run before)) →
    ∃ published, result.1 = .ok (.Ok published) ∧ published.control = descriptor.candidate.next_state ∧
      published.key_id = descriptor.candidate.key_id := by
  dsimp only
  intro supported
  let cfg := controlRuntime initial prepared
  obtain ⟨pending, run, state, _sending, _receiving, _sendChain, _receiveChain, _material,
      plaintext, encoding, _sequence, header, prefixed⟩ :=
    build_service_control_world_run cfg direction stop current reference descriptor before rooted
  rw [run] at supported
  have foundAfter := (server_store_render cfg.setup.source root before (buildScheduleAfter before) rfl).trans found
  simpa only [state] using
    (control_completion_success initial prepared owned root (controlWorld direction) stop current pending header
      (by simpa only [state] using one)
      (by simpa only [state] using plaintext) prefixed encoding
      (by simpa only [state] using matching)
      (by simpa only [state] using allocated)
      (by simpa only [state] using nextId)
      (buildScheduleAfter before) selected foundAfter (by simpa only [state] using vacant) result supported)

end Control

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.completionWorkH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.completionWorkH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_service_bind_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_service_bind_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_service_control_world_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_service_control_world_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_build_service_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_build_service_success
