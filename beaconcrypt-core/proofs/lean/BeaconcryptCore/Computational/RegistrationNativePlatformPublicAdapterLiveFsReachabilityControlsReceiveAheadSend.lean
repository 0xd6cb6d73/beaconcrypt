-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux
/-! Send-side receipts for the receive-ahead control. An actual source send of the control renders the frame with the plaintext as body, the zero tag and a commitment digest, and that digest stays in the shared commitment cache for exactly the sender's commitment preimage: its message material, its associated data, the new sequence, its sender ID and the zero tag. The message material is the functional KDF step of the sender's current send chain. These are statements about every reached outcome of the actual send for every HMAC of the control; no seal or callback success is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSend
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner (execute)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal (service aead writer)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend (Primitive implementation sealing)
local notation "setup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup
variable {Reader Response : Type}

/-- A reached commitment query returns a digest that the reached shared cache holds for the queried bytes. -/
theorem hash_cached (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (bytes : Pqxdh.Bytes) (before : PqxdhRecordLiftWorld.Primitive) (previous : Unit)
    (result : (Option Pqxdh.Bytes × PqxdhRecordLiftWorld.Primitive) × Unit)
    (supported : result ∈ support (((service hmac codec (.inr (.inl bytes))).run before).run previous)) :
    ∃ digest : CtxRomAuth.CtxDigest, result.1.1 = some digest.toList ∧ result.1.2.2 ((), bytes) = some digest := by
  change result ∈ support ((StateT.lift ((PqxdhRecordLiftWorld.primitives (setup hmac) codec
    (.inr (.inr (.inr (.inl bytes))))).run before) : StateT Unit ProbComp _).run previous) at supported
  rw [StateT.run_lift] at supported
  simp only [bind_pure_comp, support_map] at supported
  obtain ⟨raw, called, rfl⟩ := supported
  have forgot := PqxdhRecordLiftWorld.primitives_forget (setup hmac) codec (.inr (.inr (.inr (.inl bytes)))) before
  have projected : Prod.map id Prod.snd raw ∈ support (Prod.map id Prod.snd <$>
      (PqxdhDeploymentNative.primitives (setup hmac) codec (.inr (.inr (.inr (.inl bytes))))).run ((), before.2)) := by
    rw [← forgot, support_map]
    exact ⟨raw, called, rfl⟩
  unfold PqxdhDeploymentNative.primitives at projected
  rw [RawCtxMixedShared.shared_hash] at projected
  simp only [bind_pure_comp, Functor.map_map, support_map, Set.mem_image] at projected
  obtain ⟨drawn, drawnCalled, same⟩ := projected
  have caches := QueryImpl.withCaching_run_caches _ _ _ drawn drawnCalled
  refine ⟨drawn.1, ?_, ?_⟩
  · have := congrArg Prod.fst same
    simp only [Prod.map, id_eq] at this
    exact this.symm
  · have := congrArg Prod.snd same
    simp only [Prod.map] at this
    rw [← this]
    exact caches

/-- The reached actual control seal renders the zero-tag frame and keeps its digest cached for the sender's preimage. -/
theorem seal_cached (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (input : RawCtxSourceSend.SealInput) (ad : input.context.associatedData.length = 151)
    (small : input.context.plaintext.length ≤ 20) (before : PqxdhRecordLiftWorld.Primitive) (previous : Unit)
    (result : (Option Pqxdh.Bytes × PqxdhRecordLiftWorld.Primitive) × Unit)
    (supported : result ∈ support ((((simulateQ (service hmac codec) (RawCtxSourceSeal.sealInput input)).run before).run previous))) :
    ∃ digest : CtxRomAuth.CtxDigest, result.1.1 = some (CborTransport.render
      (RawCtxSourceSeal.frame input input.context.plaintext (List.replicate 16 0) digest.toList)) ∧
      result.1.2.2 ((), RawCtxSourceSeal.hashInput input (List.replicate 16 0)) = some digest := by
  simp only [RawCtxSourceSeal.sealInput, simulateQ_bind, simulateQ_spec_query,
    StateT.run_bind] at supported
  rw [aead] at supported
  simp only [StateT.run_pure, pure_bind, ad, List.length_replicate, ite_true] at supported
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨hashed, called, continued⟩ := supported
  obtain ⟨digest, returned, cached⟩ := hash_cached hmac codec _ _ _ hashed called
  rw [returned] at continued
  simp only [simulateQ_spec_query] at continued
  dsimp only [RawCtxSourceSeal.aeadInput] at continued
  have fits : (RawCtxSourceSeal.frame input input.context.plaintext (List.replicate 16 0) digest.toList).payload.length ≤ 100 := by
    simp only [RawCtxSourceSeal.frame, List.length_append, List.length_replicate, List.Vector.toList_length]
    omega
  rw [writer hmac codec _ fits] at continued
  simp only [StateT.run_pure, mem_support_pure_iff] at continued
  refine ⟨digest, by cases continued; rfl, ?_⟩
  cases continued
  exact cached

/-- The flattened control seal keeps the same receipt. -/
theorem seal_flat_cached (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (input : RawCtxSourceSend.SealInput) (ad : input.context.associatedData.length = 151)
    (small : input.context.plaintext.length ≤ 20) (before : Primitive)
    (result : Option Pqxdh.Bytes × Primitive)
    (supported : result ∈ support ((simulateQ (service hmac codec).flattenStateT (RawCtxSourceSeal.sealInput input)).run before)) :
    ∃ digest : CtxRomAuth.CtxDigest, result.1 = some (CborTransport.render
      (RawCtxSourceSeal.frame input input.context.plaintext (List.replicate 16 0) digest.toList)) ∧
      result.2.1.2 ((), RawCtxSourceSeal.hashInput input (List.replicate 16 0)) = some digest := by
  rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  exact seal_cached hmac codec input ad small before.1 before.2 actual called

private theorem request_eq (request : SymmetricRatchetKdfRequest) (chain : RatchetChain)
    (input : request.input = chain.bytes) (info : request.info = SYM_RATCHET_INFO) :
    request = { input := chain.bytes, info := SYM_RATCHET_INFO } := by
  cases request
  cases input
  cases info
  rfl

/-- The sender's arguments for one sealed record: the functional message material of its current chain, the next sequence and the original context. -/
def Sealed (hmac : HmacSha512) (kernel : ConcreteRatchetKernel) (context : RawCtxSourceSend.SealContext)
    (args : RawCtxSourceSend.SealInput) : Prop :=
  args.material = (interpretedStep (execute hmac) kernel.refined.send_chain).material ∧
    args.sequence.val = kernel.refined.control.send_sequence.val + 1 ∧ args.context = context

/-- Every reached actual control send returns the rendered zero-tag frame of its functional material and keeps its commitment digest cached. -/
theorem send_cached (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (kernel : ConcreteRatchetKernel) (context : RawCtxSourceSend.SealContext)
    (ad : context.associatedData.length = 151) (small : context.plaintext.length ≤ 20)
    (available : kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (before : Primitive)
    (result : (ConcreteRatchetKernel × Option RawCtxSourceSend.Encrypted) × Primitive)
    (supported : result ∈ support ((simulateQ (implementation hmac codec) (RawCtxSourceSend.send kernel context)).run before)) :
    ∃ args digest, Sealed hmac kernel context args ∧
      result.1.2 = some (RawCtxSourceSend.encrypted args (CborTransport.render
        (RawCtxSourceSeal.frame args context.plaintext (List.replicate 16 0) digest.toList))) ∧
      result.2.1.2 ((), RawCtxSourceSeal.hashInput args (List.replicate 16 0)) = some digest := by
  obtain ⟨pending, start, _entry, contextEq, input, info, sequenceEq, next, _receive, _cache⟩ :=
    RawCtxSourceSend.beginSend_fields kernel context available
  have actual := supported
  rw [RawCtxSourceSend.send, start] at actual
  obtain ⟨response, afterKdf, reply, afterSeal, kdf, sealed, same⟩ :=
    RawCtxSourceSend.requested_support (implementation hmac codec) pending before result actual
  subst same
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.kdf_leaf, mem_support_pure_iff] at kdf
  have responseEq : response = execute hmac pending.request := (Prod.mk.inj kdf).1
  obtain ⟨stepped, stepEq, fields⟩ := RawCtxSourceSend.resumeSend_fields pending response
  have steppedEq : stepped = interpretedStep (execute hmac) kernel.refined.send_chain := by
    have spec := interpretedStep_spec (execute hmac) kernel.refined.send_chain
    rw [interpretedResponse, ← request_eq pending.request kernel.refined.send_chain input info, ← responseEq, stepEq] at spec
    exact RustM.ok.inj spec
  have kept : (RawCtxSourceSend.resumeSend pending response).context = context := by
    rw [fields, contextEq]
  rw [sealing, StateT.run_map, support_map] at sealed
  obtain ⟨written, called, returned⟩ := sealed
  obtain ⟨digest, frameEq, cached⟩ := seal_flat_cached hmac codec
    (RawCtxSourceSend.arguments (RawCtxSourceSend.resumeSend pending response))
    (by change (RawCtxSourceSend.resumeSend pending response).context.associatedData.length = 151; rw [kept]; exact ad)
    (by change (RawCtxSourceSend.resumeSend pending response).context.plaintext.length ≤ 20; rw [kept]; exact small)
    afterKdf written called
  have replyEq := congrArg Prod.fst returned
  have stateEq := congrArg Prod.snd returned
  simp only [frameEq, Option.map_some] at replyEq
  refine ⟨RawCtxSourceSend.arguments (RawCtxSourceSend.resumeSend pending response), digest, ⟨?_, ?_, kept⟩, ?_, ?_⟩
  · change (RawCtxSourceSend.resumeSend pending response).material = _
    rw [fields, steppedEq]
  · change (RawCtxSourceSend.resumeSend pending response).sequence.val = _
    rw [fields]
    exact next
  · rw [← replyEq]
    simp only [RawCtxSourceSend.arguments, kept]
  · rw [← stateEq]
    exact cached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSend.hash_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSend.hash_cached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSend.seal_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSend.seal_cached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSend.seal_flat_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSend.seal_flat_cached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSend.Sealed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSend.Sealed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSend.send_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSend.send_cached
