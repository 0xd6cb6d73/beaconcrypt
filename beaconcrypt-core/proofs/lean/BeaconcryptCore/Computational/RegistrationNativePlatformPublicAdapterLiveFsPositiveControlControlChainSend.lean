-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlControlSendSeal
/-! Actual opaque ordinary sends compose their one charged lineage step and successful original sealing at the same reached state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService

/-- A requested lineage send performs the original one charged step then seals at exactly that reached primitive/platform/frame state. -/
theorem chain_send_lineage_world_run {P KemSK E Reader Response I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (pending : RawCtxChainSend.Kdf ChainH ChainH RatchetMaterial RawCtxSourceSend.SealContext)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (index : Nat)
    (request : pending.request = (direction, .lineage index))
    (primitive : PqxdhRecordLiftWorld.Primitive)
    (previous : P × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) :
    let derived : ChainH × RatchetMaterial := ((direction, .lineage (index + 1)), RawCtxFreshChainCut.concreteMaterial
      (PqxdhOrderedChainHybrids.material
        (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt setup.source (world.start direction) (world.cells direction) index)))
    let ready := RawCtxChainSend.ready pending derived
    simulateQ (CellService.impl setup.source world stop + CellService.coins)
      (((simulateQ (sendLabelsH (cellH (P := P)) (nativeBackendH setup codec reserve))
        (RawCtxChainSend.program (.requested pending))).run primitive).run previous) =
    (fun actual => (((ready.advanced, actual.1.1), actual.1.2), actual.2)) <$>
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        (((sendLabelsH (cellH (P := P)) (nativeBackendH setup codec reserve) (.inr ready)).run
          (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive primitive)).run previous) := by
  dsimp only
  rw [chain_send_requested_run]
  simp only [StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure]
  simp only [sendLabelsH, request]
  rw [lineage_derive_world_run]
  simp only [pure_bind, bind_pure_comp]

/-- Original control requested sends have joint successful support: one lineage step and sealing at its SAME actual reached state, with the returned successor kernel retained. -/
theorem control_chain_requested_supported {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (pending : RawCtxChainSend.Kdf ChainH ChainH RatchetMaterial RawCtxSourceSend.SealContext)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (index : Nat)
    (request : pending.request = (direction, .lineage index))
    (ad : pending.context.associatedData.length = 151) (small : pending.context.plaintext.length ≤ 20)
    (primitive : PqxdhRecordLiftWorld.Primitive)
    (previous : Unit × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) :
    let setup := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac
    let derived : ChainH × RatchetMaterial := ((direction, .lineage (index + 1)), RawCtxFreshChainCut.concreteMaterial
      (PqxdhOrderedChainHybrids.material
        (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt setup.source (world.start direction) (world.cells direction) index)))
    let ready := RawCtxChainSend.ready pending derived
    let input : RawCtxSourceSend.SealInput := ⟨ready.material, ready.sequence, ready.context⟩
    ∃ actual ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      (((simulateQ (sendLabelsH (cellH (P := Unit)) (nativeBackendH setup codec
        RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame))
        (RawCtxChainSend.program (.requested pending))).run primitive).run previous)),
      actual.1.1.1 = ready.advanced ∧ ∃ digest : CtxRomAuth.CtxDigest,
        actual.1.1.2 = some (RawCtxSourceSend.encrypted input (CborTransport.render
          (RawCtxSourceSeal.frame input pending.context.plaintext (List.replicate 16 0) digest.toList))) := by
  dsimp only
  let setup := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac
  let derived : ChainH × RatchetMaterial := ((direction, .lineage (index + 1)), RawCtxFreshChainCut.concreteMaterial
      (PqxdhOrderedChainHybrids.material
        (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt setup.source (world.start direction) (world.cells direction) index)))
  let ready := RawCtxChainSend.ready pending derived
  obtain ⟨sealed, sealedSupport, digest, returned⟩ := control_send_seal_world_supported
    codec world stop ready ad small
    (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive primitive) previous.1 previous.2
  refine ⟨(((ready.advanced, sealed.1.1), sealed.1.2), sealed.2), ?_, rfl, digest, returned⟩
  rw [chain_send_lineage_world_run setup codec
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame world stop pending direction index request,
    support_map]
  exact ⟨sealed, sealedSupport, rfl⟩

/-- A nonexhausted actual control send advances the SAME lineage/counter once, keeps all receive state, and returns its genuine encrypted reply at the complete reached poststate. -/
theorem control_chain_send_supported {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (kernel : KernelH) (context : RawCtxSourceSend.SealContext)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (index : Nat)
    (chain : kernel.send_chain = (direction, .lineage index))
    (available : kernel.control.send_sequence ≠ core.num.U64.MAX)
    (ad : context.associatedData.length = 151) (small : context.plaintext.length ≤ 20)
    (primitive : PqxdhRecordLiftWorld.Primitive)
    (previous : Unit × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) :
    let setup := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac
    ∃ actual ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((((callsH (cellH (P := Unit)) (nativeBackendH setup codec
        RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame)).send kernel context).run primitive).run previous)),
      actual.1.1.1.control.send_sequence.val = kernel.control.send_sequence.val + 1 ∧
      actual.1.1.1.control.receive_sequence = kernel.control.receive_sequence ∧
      actual.1.1.1.control.receive_cache = kernel.control.receive_cache ∧
      actual.1.1.1.receive_chain = kernel.receive_chain ∧ actual.1.1.1.receive_slots = kernel.receive_slots ∧
      actual.1.1.1.send_chain = (direction, .lineage (index + 1)) ∧
      ∃ encrypted, actual.1.1.2 = some encrypted ∧ encrypted.keyId = context.targetId ∧
        encrypted.sequence = actual.1.1.1.control.send_sequence := by
  dsimp only
  obtain ⟨pending, admitted, entry, ctx, request, sequence, next, receive, cache⟩ :=
    chain_send_begin_fields kernel context available
  obtain ⟨actual, member, advanced, digest, reply⟩ := control_chain_requested_supported codec
    world stop pending direction index (request.trans chain) (by simpa only [ctx] using ad)
    (by simpa only [ctx] using small) primitive previous
  refine ⟨actual, ?_, ?_, ?_, ?_, ?_, ?_, ?_, _, reply, ?_, ?_⟩
  · simpa only [callsH, RawCtxChainSend.execute, admitted] using member
  · rw [advanced]
    exact (congrArg (fun value : U64 => value.val) sequence).symm.trans next
  · rw [advanced]
    exact receive
  · rw [advanced]
    exact cache
  · rw [advanced]
    change pending.entry.receive_chain = _
    rw [entry]
  · rw [advanced]
    change pending.entry.receive_slots = _
    rw [entry]
  · rw [advanced]
    rfl
  · change pending.context.targetId = context.targetId
    rw [ctx]
  · change pending.sequence = actual.1.1.1.control.send_sequence
    rw [advanced]
    exact sequence

/-- The actual nonempty owner send publishes the SAME returned kernel and keeps the complete primitive/platform/frame poststate under the chosen World. -/
theorem owner_send_h_world_run {Metadata P KemSK E Reader Response I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (sender : U64) (plaintext : Pqxdh.Bytes) (nonempty : plaintext.isEmpty = false)
    (before : RawCtxChainOwner.State KernelH Metadata) (primitive : PqxdhRecordLiftWorld.Primitive)
    (previous : P × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) :
    simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((((RawCtxChainOwner.sendOwner (callsH (cellH (P := P)) (nativeBackendH setup codec reserve)) sender plaintext).run before).run primitive).run previous) =
    (fun actual => (((actual.1.1.2, {before with kernel := actual.1.1.1}), actual.1.2), actual.2)) <$>
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((((callsH (cellH (P := P)) (nativeBackendH setup codec reserve)).send before.kernel
          ⟨plaintext, before.expectedSender, sender, before.associatedData⟩).run primitive).run previous) := by
  rw [chain_owner_send_run _ _ _ _ nonempty]
  simp only [StateT.run_map, simulateQ_map]

/-- The actual nonempty control owner send publishes one successful successor while retaining every immutable owner field and the complete callback poststate. -/
theorem control_owner_send_supported {Metadata Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (sender : U64) (plaintext : Pqxdh.Bytes) (nonempty : plaintext.isEmpty = false)
    (before : RawCtxChainOwner.State KernelH Metadata)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (index : Nat)
    (chain : before.kernel.send_chain = (direction, .lineage index))
    (available : before.kernel.control.send_sequence ≠ core.num.U64.MAX)
    (ad : before.associatedData.length = 151) (small : plaintext.length ≤ 20)
    (primitive : PqxdhRecordLiftWorld.Primitive)
    (previous : Unit × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) :
    let setup := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac
    ∃ actual ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((((RawCtxChainOwner.sendOwner (callsH (cellH (P := Unit)) (nativeBackendH setup codec
        RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame)) sender plaintext).run before).run primitive).run previous)),
      ∃ kernel encrypted, actual.1.1 = (some encrypted, {before with kernel := kernel}) ∧
        kernel.control.send_sequence.val = before.kernel.control.send_sequence.val + 1 ∧
        kernel.control.receive_sequence = before.kernel.control.receive_sequence ∧
        kernel.control.receive_cache = before.kernel.control.receive_cache ∧
        kernel.receive_chain = before.kernel.receive_chain ∧ kernel.receive_slots = before.kernel.receive_slots ∧
        kernel.send_chain = (direction, .lineage (index + 1)) ∧
        encrypted.keyId = before.expectedSender ∧ encrypted.sequence = kernel.control.send_sequence := by
  dsimp only
  obtain ⟨called, member, next, receive, cache, receiveChain, slots, successor, encrypted, reply, target, sequence⟩ :=
    control_chain_send_supported codec world stop before.kernel
      ⟨plaintext, before.expectedSender, sender, before.associatedData⟩ direction index chain available ad small primitive previous
  refine ⟨(((called.1.1.2, {before with kernel := called.1.1.1}), called.1.2), called.2),
    ?_, called.1.1.1, encrypted, ?_, next, receive, cache, receiveChain, slots, successor, target, sequence⟩
  · rw [owner_send_h_world_run _ _ _ _ _ _ _ nonempty, support_map]
    exact ⟨called, member, rfl⟩
  · simp only [reply]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.chain_send_lineage_world_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.chain_send_lineage_world_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_chain_requested_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_chain_requested_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_chain_send_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_chain_send_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.owner_send_h_world_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.owner_send_h_world_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_owner_send_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_owner_send_supported
