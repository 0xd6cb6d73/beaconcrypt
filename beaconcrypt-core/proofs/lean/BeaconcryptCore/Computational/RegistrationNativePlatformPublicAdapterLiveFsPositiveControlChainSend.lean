-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRegisteredRouting
/-! Actual nonexhausted opaque-chain sends retain the original counter, ordered callbacks and full reached states. Chosen-World lineage derivation stays in the same service. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat}

/-- Original nonexhausted admission requests exactly the actual old opaque chain and increments the send counter once, keeping all receive control. -/
theorem chain_send_begin_fields {Context : Type} (kernel : KernelH) (context : Context)
    (available : kernel.control.send_sequence ≠ core.num.U64.MAX) :
    ∃ pending : RawCtxChainSend.Kdf ChainH ChainH RatchetMaterial Context,
      RawCtxChainSend.normalBegin kernel context = .requested pending ∧
      pending.entry = kernel ∧ pending.context = context ∧ pending.request = kernel.send_chain ∧
      pending.sequence = pending.committed_control.send_sequence ∧
      pending.sequence.val = kernel.control.send_sequence.val + 1 ∧
      pending.committed_control.receive_sequence = kernel.control.receive_sequence ∧
      pending.committed_control.receive_cache = kernel.control.receive_cache := by
  obtain ⟨advanced, executed, send, receive, cache, sequence, key⟩ :=
    beaconcrypt_core.ratchet.control.advance_send_ok kernel.control available
  let pending : RawCtxChainSend.Kdf ChainH ChainH RatchetMaterial Context :=
    ⟨kernel, context, advanced.state, advanced.key, advanced.state.send_sequence, kernel.send_chain⟩
  refine ⟨pending, ?_, rfl, rfl, rfl, rfl, send, receive, cache⟩
  apply RustM.ok.inj
  rw [← RawCtxChainSend.normalBegin_exact]
  simp [RawCtxChainSend.beginSend, executed, sequence, key,
    beaconcrypt_core.ratchet.control.SendKey.impl.sequence,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.U64.Insts.CoreCmpPartialEqU64,
    beaconcrypt_core.ratchet.control.RatchetState.impl.send_sequence, pending]

/-- The literal requested send runs its original chain callback then its original seal callback at the actual reached state, including optional seal failure. -/
theorem chain_send_requested_run {Context Output State : Type} {m : Type → Type}
    [Monad m] [LawfulMonad m]
    (impl : QueryImpl (RawCtxChainSend.SendSpec ChainH ChainH RatchetMaterial Context Output) (StateT State m))
    (pending : RawCtxChainSend.Kdf ChainH ChainH RatchetMaterial Context) (before : State) :
    (simulateQ impl (RawCtxChainSend.program (.requested pending))).run before = (do
      let derived ← (impl (.inl pending.request)).run before
      let ready := RawCtxChainSend.ready pending derived.1
      let sealed ← (impl (.inr ready)).run derived.2
      pure ((ready.advanced, sealed.1), sealed.2)) := by
  simp only [RawCtxChainSend.program, simulateQ_bind, simulateQ_spec_query,
    StateT.run_bind, simulateQ_pure, StateT.run_pure]

/-- Every actual requested result retains BOTH callback poststates and the SAME advanced kernel, without fixing either optional reply or any primitive state. -/
theorem chain_send_requested_supported {Context Output State : Type}
    (impl : QueryImpl (RawCtxChainSend.SendSpec ChainH ChainH RatchetMaterial Context Output) (StateT State ProbComp))
    (pending : RawCtxChainSend.Kdf ChainH ChainH RatchetMaterial Context) (before : State)
    (result : (KernelH × Option Output) × State)
    (supported : result ∈ support ((simulateQ impl (RawCtxChainSend.program (.requested pending))).run before)) :
    ∃ derived afterKdf reply afterSeal,
      (derived, afterKdf) ∈ support ((impl (.inl pending.request)).run before) ∧
      (reply, afterSeal) ∈ support ((impl (.inr (RawCtxChainSend.ready pending derived))).run afterKdf) ∧
      result = (((RawCtxChainSend.ready pending derived).advanced, reply), afterSeal) := by
  rw [chain_send_requested_run] at supported
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨⟨derived, afterKdf⟩, kdf, ⟨reply, afterSeal⟩, sealedSupport, same⟩ := supported
  exact ⟨derived, afterKdf, reply, afterSeal, kdf, sealedSupport, same⟩

/-- The SAME two supported callbacks compose into their actual complete requested send result; neither intermediate state is prescribed independently. -/
theorem chain_send_requested_support {Context Output State : Type}
    (impl : QueryImpl (RawCtxChainSend.SendSpec ChainH ChainH RatchetMaterial Context Output) (StateT State ProbComp))
    (pending : RawCtxChainSend.Kdf ChainH ChainH RatchetMaterial Context)
    (before afterKdf afterSeal : State) (derived : ChainH × RatchetMaterial) (reply : Option Output)
    (kdf : (derived, afterKdf) ∈ support ((impl (.inl pending.request)).run before))
    (sealed : (reply, afterSeal) ∈ support ((impl (.inr (RawCtxChainSend.ready pending derived))).run afterKdf)) :
    (((RawCtxChainSend.ready pending derived).advanced, reply), afterSeal) ∈
      support ((simulateQ impl (RawCtxChainSend.program (.requested pending))).run before) := by
  rw [chain_send_requested_run]
  refine (mem_support_bind_iff _ _ _).2 ⟨(derived, afterKdf), kdf, ?_⟩
  refine (mem_support_bind_iff _ _ _).2 ⟨(reply, afterSeal), sealed, ?_⟩
  exact Set.mem_singleton _

/-- Every actual nonexhausted opaque send keeps its two reached callback states, advances the counter once and publishes its real successor chain even when the seal reply is None. -/
theorem chain_send_nonexhausted_supported {Context Output State : Type}
    (impl : QueryImpl (RawCtxChainSend.SendSpec ChainH ChainH RatchetMaterial Context Output) (StateT State ProbComp))
    (kernel : KernelH) (context : Context) (before : State)
    (available : kernel.control.send_sequence ≠ core.num.U64.MAX)
    (result : (KernelH × Option Output) × State)
    (supported : result ∈ support ((simulateQ impl (RawCtxChainSend.execute kernel context)).run before)) :
    ∃ pending derived afterKdf,
      pending.entry = kernel ∧ pending.context = context ∧ pending.request = kernel.send_chain ∧
      (derived, afterKdf) ∈ support ((impl (.inl pending.request)).run before) ∧
      (result.1.2, result.2) ∈ support ((impl (.inr (RawCtxChainSend.ready pending derived))).run afterKdf) ∧
      result.1.1 = (RawCtxChainSend.ready pending derived).advanced ∧
      result.1.1.control.send_sequence.val = kernel.control.send_sequence.val + 1 ∧
      result.1.1.control.receive_sequence = kernel.control.receive_sequence ∧
      result.1.1.control.receive_cache = kernel.control.receive_cache ∧
      result.1.1.receive_chain = kernel.receive_chain ∧ result.1.1.receive_slots = kernel.receive_slots ∧
      result.1.1.send_chain = derived.1 := by
  obtain ⟨pending, admitted, entry, ctx, request, sequence, next, receive, cache⟩ :=
    chain_send_begin_fields kernel context available
  rw [RawCtxChainSend.execute, admitted] at supported
  obtain ⟨derived, afterKdf, reply, afterSeal, kdf, sealed, rfl⟩ :=
    chain_send_requested_supported impl pending before result supported
  refine ⟨pending, derived, afterKdf, entry, ctx, request, kdf, sealed, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · change pending.committed_control.send_sequence.val = _
    rw [← sequence]
    exact next
  · exact receive
  · exact cache
  · change pending.entry.receive_chain = _
    rw [entry]
  · change pending.entry.receive_slots = _
    rw [entry]

/-- The actual lineage step reads one material cell in the SAME chosen World and returns only the successor opaque handle and that material. -/
theorem lineage_step_world_run (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (index : Nat) :
    simulateQ (CellService.impl source world stop + CellService.coins) (chainStep (direction, .lineage index)) =
      pure ((direction, .lineage (index + 1)), RawCtxFreshChainCut.concreteMaterial
        (PqxdhOrderedChainHybrids.material
          (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt source (world.start direction) (world.cells direction) index))) := by
  simp only [chainStep, RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step,
    simulateQ_bind, simulateQ_spec_query, lineageCells, simulateQ_pure,
    simulateQ_map]
  rfl

/-- The actual lifted lineage derivation retains its full platform/frame poststate and performs the original primitive charge under any chosen World. -/
theorem lineage_derive_world_run {P : Type}
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (index : Nat)
    (primitive : PqxdhRecordLiftWorld.Primitive)
    (previous : P × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) :
    simulateQ (CellService.impl source world stop + CellService.coins)
      (((deriveH (cellH (P := P)) (direction, .lineage index)).run primitive).run previous) =
      pure ((((direction, .lineage (index + 1)), RawCtxFreshChainCut.concreteMaterial
        (PqxdhOrderedChainHybrids.material
          (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt source (world.start direction) (world.cells direction) index))),
          RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive primitive), previous) := by
  rfl

/-- A nonempty actual owner send calls the SAME opaque send once and retains the returned kernel even for None, together with all owner metadata and base effects. -/
theorem chain_owner_send_run {Metadata : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (calls : RawCtxChainOwner.Calls KernelH m) (sender : U64) (plaintext : Pqxdh.Bytes)
    (before : RawCtxChainOwner.State KernelH Metadata) (nonempty : plaintext.isEmpty = false) :
    (RawCtxChainOwner.sendOwner calls sender plaintext).run before =
      (fun result => (result.2, {before with kernel := result.1})) <$>
        calls.send before.kernel ⟨plaintext, before.expectedSender, sender, before.associatedData⟩ := by
  simp only [StateT.run, RawCtxChainOwner.sendOwner, nonempty, Bool.false_eq_true, ite_false, bind_pure_comp]

/-- The three original selected eager cells retain identical complete material slots while their opaque successor handles advance, including the target cell's distinct zero successor bytes. -/
theorem lineage_step_control_world_run (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (index : Nat) (bounded : index < 3) :
    simulateQ (CellService.impl source (controlWorld direction) stop + CellService.coins)
      (chainStep (direction, .lineage index)) =
      pure ((direction, .lineage (index + 1)), RawCtxFreshChainCut.concreteMaterial
        (controlWord 1, List.Vector.replicate 12 0)) := by
  rw [lineage_step_world_run]
  have slots (next : UInt8) : PqxdhOrderedChainHybrids.material (controlCell next) =
      (controlWord 1, List.Vector.replicate 12 0) := congrArg Prod.fst (controlCell_slots next)
  have casesIndex : index = 0 ∨ index = 1 ∨ index = 2 := by omega
  rcases casesIndex with rfl | rfl | rfl <;>
    simp [controlWorld, RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt, slots]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.chain_send_begin_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.chain_send_begin_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.chain_send_requested_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.chain_send_requested_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.chain_send_requested_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.chain_send_requested_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.lineage_step_world_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.lineage_step_world_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.lineage_derive_world_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.lineage_derive_world_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.chain_send_requested_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.chain_send_requested_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.chain_send_nonexhausted_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.chain_send_nonexhausted_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.chain_owner_send_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.chain_owner_send_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.lineage_step_control_world_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.lineage_step_control_world_run
