-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerPost
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPending
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell
/-! An initial-record capability retains opaque material and an opaque post-initialization kernel. Literal source resumes at fixed placeholder material determine only the public fields; private interpretation restores the actual material. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending
open BeaconcryptCore.Refinement
open RegistrationRecords
open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post)
open RegistrationNativePlatformPublicAdapterInitialPayloadServerPost (erase)

private theorem material_assemble (key next : RootOutput) (nonce : PqxdhFullSecretInputKdf.NonceOutput) :
    PqxdhOrderedChainHybrids.material (RawCtxKdfRequestTable.assemble (key, next, nonce)) = (key, nonce) :=
  congrArg (fun parts => (parts.1, parts.2.2))
    (PqxdhProjectionCollisions.jointKdfStreamProjectionEquiv.apply_symm_apply (key, next, nonce))

private theorem post_material (initial : registration.ServerInitialKdf) (root : Std.Array U8 32#usize)
    (role : initial.pending = PqxdhInitialRatchetComplementarity.serverPending root)
    (first second : RootOutput) (leftNonce rightNonce : PqxdhFullSecretInputKdf.NonceOutput) (seed : PqxdhRecordLiftSeed.Seed) :
    erase (RegistrationSeedErasure.selected initial
      (RawCtxSelectedInitialConstructor.response64 (RegistrationBoundKeySchedule.zero ++ seed.2))
      (RawCtxKdfRequestTable.fullResponse (RawCtxKdfRequestTable.assemble (first, seed.1, leftNonce)))) =
    erase (RegistrationSeedErasure.selected initial
      (RawCtxSelectedInitialConstructor.response64 (RegistrationBoundKeySchedule.zero ++ seed.2))
      (RawCtxKdfRequestTable.fullResponse (RawCtxKdfRequestTable.assemble (second, seed.1, rightNonce)))) := by
  obtain ⟨bound, boundRun, _boundBytes⟩ := registration_key_id_binding_abs initial.candidate.key_id
  have contextRun : record_effects.SealFrameContext.registration initial.application initial.candidate.key_id
      initial.candidate.server_identity_key_id initial.binding.associated_data = .ok (serverRecordContext initial bound) := by
    simp [record_effects.SealFrameContext.registration, boundRun, pqxdh.RegistrationKeyIdBinding.as_bytes, serverRecordContext]
  simp only [RegistrationSeedErasure.selected, registration.ServerInitialKdf.resume, pqxdh.server_abort_candidate,
    RegistrationSeedErasure.initial_kernel initial root role, pqxdh.ServerRegistrationCandidate.impl.key_id,
    pqxdh.ServerRegistrationCandidate.impl.server_identity_key_id, session.CompletedRegistrationBinding.impl.associated_data,
    contextRun, bind_tc_ok]
  obtain ⟨empty, emptyRun⟩ : ∃ result, core.slice.Slice.is_empty initial.application = .ok result := ⟨_, rfl⟩
  simp only [ConcreteRatchetKernel.from_counters, ratchet.refined.RefinedRatchet.from_counters,
    ratchet.control.RatchetState.from_counters, ratchet.control.SequenceCache.empty, ratchet.refined.empty_material_slots,
    bind_tc_ok, record_effects.begin_record_send, serverRecordContext, emptyRun]
  cases empty
  all_goals simp only [Bool.false_eq_true, ite_false, ite_true, core.option.Option.is_none, core.option.Option.is_some,
    bind_tc_ok, begin_send, ratchet.control.advance_send]
  all_goals simp only [ite_eq_right (by decide : 0#u64 ≠ core.num.U64.MAX),
    show (0#u64 + 1#u64 : RustM _) = .ok 1#u64 from rfl, bind_tc_ok, ratchet.control.SendKey.impl.sequence,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.U64.Insts.CoreCmpPartialEqU64, beq_self_eq_true,
    ratchet.control.RatchetState.impl.send_sequence, ite_true, RatchetChain.as_bytes, SymmetricRatchetKdfRequest.new,
    registration.ServerInitialSeal.resume, record_effects.RecordSendKdf.resume, SendKdf.resume,
    PqxdhRecordLiftSeed.response_step, PqxdhRecordLiftSeed.assembled_next, material_assemble]
  all_goals simp only [Bool.true_eq_false, decide_false, Bool.false_eq_true, ite_false, bind_tc_ok, erase, Post.ofPending]

/-- Removing consumed material from literal supplied KDF resumes gives identical public fields for all keys and nonces, at the same source initializer and seed. -/
theorem pending_fields (initial : RegistrationBoundKeySchedule.PublicInitial)
    (first second : PqxdhDeploymentHiddenLayout.Material) (seed : PqxdhRecordLiftSeed.Seed) :
    Post.ofPending (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial first seed) =
      Post.ofPending (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial second seed) := by
  rcases first with ⟨first, leftNonce⟩
  rcases second with ⟨second, rightNonce⟩
  have same := post_material (RegistrationBoundKeySchedule.restore initial)
    (PqxdhRootTableInitialization.rootArray RegistrationBoundKeySchedule.zero) rfl first second leftNonce rightNonce seed
  change erase (RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial)
      (RawCtxSelectedInitialConstructor.response64 (RegistrationBoundKeySchedule.zero ++ seed.2))
      (RawCtxKdfRequestTable.fullResponse (PqxdhDeploymentHiddenLayout.joinOutput (first, leftNonce) seed).1)) =
    erase (RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial)
      (RawCtxSelectedInitialConstructor.response64 (RegistrationBoundKeySchedule.zero ++ seed.2))
      (RawCtxKdfRequestTable.fullResponse (PqxdhDeploymentHiddenLayout.joinOutput (second, rightNonce) seed).1)) at same
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_selected,
    RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_selected] at same
  exact core.result.Result.Ok.inj (RustM.ok.inj same)

open RawCtxSelectedMessageKey (Slot)
variable {K : Type}

/-- The executable capability contains public source fields, an opaque kernel and an opaque material slot. -/
structure Pending (K : Type) where
  state : registration.ServerRecordState
  kernel : K
  context : record_effects.SealFrameContext
  logical : ratchet.control.SendKey
  sequence : U64
  material : Slot

private def dummySeed : PqxdhRecordLiftSeed.Seed :=
  (RegistrationBoundKeySchedule.zero, RegistrationBoundKeySchedule.zero)

private def dummyMaterial : PqxdhDeploymentHiddenLayout.Material :=
  (RegistrationBoundKeySchedule.zero, List.Vector.replicate 12 0)

/-- Fixed dummy material supplies only public source fields; neither the selected key nor the hidden chain is evaluated here. -/
noncomputable def pending (initial : RegistrationBoundKeySchedule.PublicInitial) (material : Slot) (kernel : K) : Pending K :=
  let template := RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial dummyMaterial dummySeed
  ⟨template.state, kernel, template.pending.seal.context, template.pending.seal.logical, template.pending.seal.sequence, material⟩

/-- Material is reconstructed only on the private source side. -/
def native (interpret : K → ratchet.concrete.ConcreteRatchetKernel) (key : RootOutput) (value : Pending K) : registration.ServerRecordAead :=
  ⟨value.state, ⟨⟨interpret value.kernel, value.context, value.logical, value.sequence, RawCtxSelectedMessageKey.interpret key value.material⟩⟩⟩

/-- This material-valued reference capability belongs only to the private source interpretation. -/
noncomputable def sourcePending (initial : RegistrationBoundKeySchedule.PublicInitial)
    (material : PqxdhDeploymentHiddenLayout.Material) (kernel : K) :
    RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending K :=
  let template := RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial material dummySeed
  ⟨template.state, kernel, template.pending.seal.context, template.pending.seal.logical, template.pending.seal.sequence, template.pending.seal.material⟩

private theorem native_pending (interpret : K → ratchet.concrete.ConcreteRatchetKernel) (key : RootOutput)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (material : PqxdhDeploymentHiddenLayout.Material)
    (slot : Slot) (kernel : K) (realized : RawCtxSelectedMessageKey.interpret key slot = RawCtxFreshChainCut.concreteMaterial material) :
    native interpret key (pending initial slot kernel) =
      RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native interpret (sourcePending initial material kernel) := by
  have fields := pending_fields initial dummyMaterial material dummySeed
  have stored := RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_material initial material dummySeed
  have moved := congrArg (fun post : Post =>
    (⟨post.state, ⟨⟨interpret kernel, post.context, post.logical, post.sequence,
      RawCtxFreshChainCut.concreteMaterial material⟩⟩⟩ : registration.ServerRecordAead)) fields
  simpa only [native, pending, sourcePending, Post.ofPending,
    RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native, realized, stored] using moved

/-- Every actual cell reply restores the same native capability, including selected/known byte aliases, without a supplied material or public-field equation. -/
theorem native_source (interpret : K → ratchet.concrete.ConcreteRatchetKernel)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (start : RootOutput)
    (cells : List PqxdhFullSecretInputKdf.FullOutput) (target index : Nat)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (kernel : K) :
    native interpret (RegistrationNativePlatformPublicAdapterLiveFsCtxCell.keyAt source start cells target)
      (pending initial (RegistrationNativePlatformPublicAdapterLiveFsCtxCell.slotAt source start cells target index) kernel) =
    RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native interpret
      (sourcePending initial (PqxdhOrderedChainHybrids.material
        (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt source start cells index)) kernel) :=
  native_pending interpret _ initial _ _ kernel
    (RegistrationNativePlatformPublicAdapterLiveFsCtxCell.slot_exact source start cells target index)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.pending_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.pending_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.pending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.sourcePending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.sourcePending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.pending excludes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.sourcePending, BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel.nativeKernel]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.pending_fields, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.slot_exact]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.pending_fields includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_selected, BeaconcryptCore.Computational.RegistrationSeedErasure.selected]
