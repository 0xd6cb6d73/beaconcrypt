-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRoutes
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime
/-! Exact finite send receipts retain the actual KDF cut, material, complete advanced kernel and rendered source frame. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux
attribute [local irreducible] interpretedStep RawCtxSourceHkdf.response
open PqxdhSecretInputKdf (HmacSha512)
private abbrev AD := Std.Array U8 151#usize
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend (Primitive implementation sealing seal_flat)

/-- Exact one-step sender evolution, with every retained receive field unchanged. -/
def Progress (hmac : HmacSha512) (before after : ConcreteRatchetKernel) (message : RawCtxSourceSend.Encrypted) : Prop :=
  message.sequence.val = before.refined.control.send_sequence.val + 1 ∧
    after.refined.control.send_sequence = message.sequence ∧
    after.refined.send_chain = (interpretedStep
      (RawCtxSourceHkdf.response (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac).source.crypto)
      before.refined.send_chain).chain ∧
    after.refined.control.receive_sequence = before.refined.control.receive_sequence ∧
    after.refined.control.receive_cache = before.refined.control.receive_cache ∧
    after.refined.receive_chain = before.refined.receive_chain ∧
    after.refined.receive_slots = before.refined.receive_slots

/-- Changing the registration KEM tag leaves the actual record primitives and all their state effects identical. -/
theorem tagged_primitives {Reader Response : Type} (sharedTag : PqxdhSecretInputKdf.RootOutput) (hmac : HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) :
    RegistrationNativePlatformOrdinaryWorld.primitives
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac) codec
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame =
    RegistrationNativePlatformOrdinaryWorld.primitives
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac) codec
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame := rfl

/-- The actual counted KDF leaf returns the selected complete functional stream and retains the shared cache. -/
theorem kdf_leaf {Reader Response : Type} (hmac : HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (request : SymmetricRatchetKdfRequest) (before : Primitive) :
    (implementation hmac codec (.inl request)).run before =
      pure (RawCtxSourceHkdf.response (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac).source.crypto request,
        (({ before.1.1 with native := Function.update before.1.1.native .kdf (before.1.1.native .kdf + 1) }, before.1.2), before.2)) := by
  rfl

/-- Every supported finite source send retains the coupled complete response and its actual frame. -/
theorem send_receipt {Reader Response : Type} (hmac : HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (kernel : ConcreteRatchetKernel) (context : RawCtxSourceSend.SealContext)
    (ad : context.associatedData.length = 151) (small : context.plaintext.length ≤ 20)
    (available : kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (before : Primitive)
    (result : (ConcreteRatchetKernel × Option RawCtxSourceSend.Encrypted) × Primitive)
    (supported : result ∈ support ((simulateQ (implementation hmac codec) (RawCtxSourceSend.send kernel context)).run before)) :
    ∃ pending response afterKdf stepped, ∃ digest : CtxRomAuth.CtxDigest,
      pending.entry = kernel ∧ pending.context = context ∧
      pending.request.input = kernel.refined.send_chain.bytes ∧ pending.request.info = SYM_RATCHET_INFO ∧
      response = RawCtxSourceHkdf.response (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac).source.crypto pending.request ∧
      (response, afterKdf) ∈ support ((implementation hmac codec (.inl pending.request)).run before) ∧
      ratchet_step_from_response response = .ok stepped ∧
      result.1.1 = { refined := { kernel.refined with control := pending.committed_control, send_chain := stepped.chain } } ∧
      result.1.2 = some (RawCtxSourceSend.encrypted
        (RawCtxSourceSend.arguments (RawCtxSourceSend.resumeSend pending response))
        (CborTransport.render (RawCtxSourceSeal.frame
          (RawCtxSourceSend.arguments (RawCtxSourceSend.resumeSend pending response))
          context.plaintext (List.replicate 16 0) digest.toList))) ∧
      (RawCtxSourceSend.resumeSend pending response).sequence = pending.sequence ∧
      (RawCtxSourceSend.resumeSend pending response).material = stepped.material ∧
      (RawCtxSourceSend.resumeSend pending response).context = context ∧
      pending.sequence = pending.committed_control.send_sequence ∧
      pending.sequence.val = kernel.refined.control.send_sequence.val + 1 ∧
      result.1.1.refined.control.send_sequence.val = kernel.refined.control.send_sequence.val + 1 ∧
      result.1.1.refined.control.receive_sequence = kernel.refined.control.receive_sequence ∧
      result.1.1.refined.control.receive_cache = kernel.refined.control.receive_cache ∧
      result.1.1.refined.receive_chain = kernel.refined.receive_chain ∧
      result.1.1.refined.receive_slots = kernel.refined.receive_slots := by
  obtain ⟨pending, start, entry, originalContext, input, info, seqEq, next, receive, cache⟩ :=
    RawCtxSourceSend.beginSend_fields kernel context available
  have actual := supported
  rw [RawCtxSourceSend.send, start] at actual
  obtain ⟨response, afterKdf, reply, afterSeal, kdf, sealed, same⟩ :=
    RawCtxSourceSend.requested_support (implementation hmac codec) pending before result actual
  have kdfEq := kdf
  rw [kdf_leaf] at kdfEq
  simp only [mem_support_pure_iff, Prod.mk.injEq] at kdfEq
  obtain ⟨stepped, split, ready⟩ := RawCtxSourceSend.resumeSend_fields pending response
  have kept : (RawCtxSourceSend.resumeSend pending response).context = context := by
    rw [ready, originalContext]
  rw [sealing, StateT.run_map, support_map] at sealed
  obtain ⟨written, called, returned⟩ := sealed
  obtain ⟨digest, frameEq⟩ := seal_flat hmac codec
    (RawCtxSourceSend.arguments (RawCtxSourceSend.resumeSend pending response))
    (by change (RawCtxSourceSend.resumeSend pending response).context.associatedData.length = 151; rw [kept]; exact ad)
    (by change (RawCtxSourceSend.resumeSend pending response).context.plaintext.length ≤ 20; rw [kept]; exact small)
    afterKdf written called
  have returnedReply := congrArg Prod.fst returned
  simp only [frameEq, Option.map_some] at returnedReply
  rw [same]
  refine ⟨pending, response, afterKdf, stepped, digest, entry, originalContext, input, info, kdfEq.1, kdf, split, ?_, ?_, ?_, ?_, kept, seqEq, next, ?_⟩
  · rw [ready, entry]
  · rw [← returnedReply]
    simp only [RawCtxSourceSend.arguments, kept]
  · rw [ready]
  · rw [ready]
  · simp only [ready, entry, ← seqEq, next, receive, cache, and_self]

private theorem request_fields (request expected : SymmetricRatchetKdfRequest)
    (inputEq : request.input = expected.input) (infoEq : request.info = expected.info) : request = expected := by
  cases request
  cases expected
  cases inputEq
  cases infoEq
  rfl

/-- The finite send publishes the next sequence and advances the selected functional chain, preserving every receive field. -/
theorem send_progress {Reader Response : Type} (hmac : HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (kernel : ConcreteRatchetKernel) (context : RawCtxSourceSend.SealContext)
    (ad : context.associatedData.length = 151) (small : context.plaintext.length ≤ 20)
    (available : kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (before : Primitive)
    (result : (ConcreteRatchetKernel × Option RawCtxSourceSend.Encrypted) × Primitive)
    (supported : result ∈ support ((simulateQ (implementation hmac codec) (RawCtxSourceSend.send kernel context)).run before)) :
    ∃ message, result.1.2 = some message ∧ message.keyId = context.targetId ∧
      Progress hmac kernel result.1.1 message := by
  obtain ⟨pending, response, afterKdf, stepped, digest, _entry, _originalContext, input, info, responseEq,
    _kdf, split, advanced, reply, wireSeq, _material, readyContext, seqEq, next, _counter, receive, cache, chain, slots⟩ :=
    send_receipt hmac codec kernel context ad small available before result supported
  have requestEq : pending.request = ⟨kernel.refined.send_chain.bytes, SYM_RATCHET_INFO⟩ := by
    exact request_fields pending.request _ input info
  have steppedEq : stepped = interpretedStep
      (RawCtxSourceHkdf.response (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac).source.crypto)
      kernel.refined.send_chain := by
    have canonical : response = interpretedResponse
        (RawCtxSourceHkdf.response (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac).source.crypto)
        kernel.refined.send_chain :=
      responseEq.trans (congrArg
        (RawCtxSourceHkdf.response (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac).source.crypto) requestEq)
    exact RustM.ok.inj (split.symm.trans ((congrArg ratchet_step_from_response canonical).trans (interpretedStep_spec _ _)))
  refine ⟨_, reply, ?_, ?_⟩
  · change (RawCtxSourceSend.resumeSend pending response).context.targetId = context.targetId
    exact congrArg RawCtxSourceSend.SealContext.targetId readyContext
  unfold Progress
  refine ⟨?_, ?_, ?_, receive, cache, chain, slots⟩
  · change (RawCtxSourceSend.resumeSend pending response).sequence.val = _
    rw [wireSeq]
    exact next
  · rw [advanced]
    change pending.committed_control.send_sequence = (RawCtxSourceSend.resumeSend pending response).sequence
    exact seqEq.symm.trans wireSeq.symm
  · rw [advanced, steppedEq]

/-- The actual stored-owner send retains the same exact next chain and publication sequence. -/
theorem owner_progress {Reader Response Metadata : Type} (hmac : HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (plaintext : Pqxdh.Bytes)
    (owner : RawCtxWholeOwner.OwnerState Metadata) (nonempty : plaintext.isEmpty = false)
    (ad : owner.owner.associatedData.length = 151) (small : plaintext.length ≤ 20)
    (available : owner.owner.kernel.refined.control.send_sequence ≠ core.num.U64.MAX)
    (before : Primitive) (result : (Option RawCtxSourceSend.Encrypted × RawCtxWholeOwner.OwnerState Metadata) × Primitive)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner.backend hmac codec)
      ((RawCtxMixedOwner.ownerImpl sender read (.inl plaintext)).run owner)).run before)) :
    ∃ message, result.1.1 = some message ∧ message.keyId = owner.owner.expectedSender ∧
      Progress hmac owner.owner.kernel result.1.2.owner.kernel message ∧
      result.1.2.owner.expectedSender = owner.owner.expectedSender ∧
      result.1.2.owner.associatedData = owner.owner.associatedData ∧ result.1.2.rawAttempts = owner.rawAttempts := by
  let context : RawCtxSourceSend.SealContext := ⟨plaintext, owner.owner.expectedSender, sender, owner.owner.associatedData⟩
  change result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner.backend hmac codec)
    (simulateQ RawCtxMixedOwner.sendAdapter ((RawCtxSourceSend.sendOwner sender plaintext).run owner))).run before) at supported
  rw [← QueryImpl.simulateQ_compose] at supported
  unfold RawCtxSourceSend.sendOwner at supported
  dsimp only [StateT.run] at supported
  simp only [nonempty, Bool.false_eq_true, ite_false] at supported
  change result ∈ support ((simulateQ
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner.backend hmac codec ∘ₛ RawCtxMixedOwner.sendAdapter) (do
    let sent ← simulateQ RawCtxSourceSend.adapter (RawCtxSourceSend.send owner.owner.kernel context)
    pure (sent.2, {owner with owner := {owner.owner with kernel := sent.1}}))).run before) at supported
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨sent, called, same⟩ := supported
  rw [← QueryImpl.simulateQ_compose, RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner.send_callback] at called
  obtain ⟨message, returned, target, progress⟩ :=
    send_progress hmac codec owner.owner.kernel context ad small available before sent called
  cases same
  exact ⟨message, returned, target, progress, rfl, rfl, rfl⟩

private theorem logged_support {S X : Type}
    (run : QueryImpl RawCtxMixedOwner.NativeSpec (StateT S ProbComp))
    (work : OracleComp RawCtxMixedOwner.NativeSpec X) (before : S)
    (result : (X × List PqxdhDeploymentNative.Frame) × S)
    (supported : result ∈ support ((simulateQ run (PqxdhDeploymentNative.logged work)).run before)) :
    (result.1.1, result.2) ∈ support ((simulateQ run work).run before) := by
  have erased := congrArg (fun program => (simulateQ run program).run before)
    (PqxdhDeploymentNative.logged_forget work [])
  simp only [simulateQ_map, StateT.run_map] at erased
  rw [← erased, support_map]
  exact ⟨result, supported, rfl⟩

/-- Retaining the actual attempted-frame journal preserves the full finite owner-send receipt. -/
theorem owner_logged_progress {Reader Response Metadata : Type} (hmac : HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (plaintext : Pqxdh.Bytes)
    (owner : RawCtxWholeOwner.OwnerState Metadata) (nonempty : plaintext.isEmpty = false)
    (ad : owner.owner.associatedData.length = 151) (small : plaintext.length ≤ 20)
    (available : owner.owner.kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (before : Primitive)
    (result : ((Option RawCtxSourceSend.Encrypted × RawCtxWholeOwner.OwnerState Metadata) × List PqxdhDeploymentNative.Frame) × Primitive)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner.backend hmac codec)
      (PqxdhDeploymentNative.logged ((RawCtxMixedOwner.ownerImpl sender read (.inl plaintext)).run owner))).run before)) :
    ∃ message, result.1.1.1 = some message ∧ message.keyId = owner.owner.expectedSender ∧
      Progress hmac owner.owner.kernel result.1.1.2.owner.kernel message ∧
      result.1.1.2.owner.expectedSender = owner.owner.expectedSender ∧
      result.1.1.2.owner.associatedData = owner.owner.associatedData ∧ result.1.1.2.rawAttempts = owner.rawAttempts := by
  exact owner_progress hmac codec sender read plaintext owner nonempty ad small available before
    (result.1.1, result.2) (logged_support _ _ _ _ supported)

private theorem map_apply {S A B : Type} (observe : A → B) (work : StateT S ProbComp A) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- The current AD151 Server route retains the selected peer and exact finite send progress. -/
theorem server_route_progress {Reader Response : Type} (hmac : HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (sender : Unit → U64) (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (plaintext : Pqxdh.Bytes) (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20)
    (kid : U64) (state : RawCtxServerRouting.State Unit (AD))
    (peer : RawCtxServerRouting.Peer (AD)) (found : state.server.peers kid = some peer)
    (available : peer.kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (before : Primitive)
    (result : ((Option RawCtxSourceSend.Encrypted × RawCtxServerRouting.State Unit (AD)) × List PqxdhDeploymentNative.Frame) × Primitive)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner.backend hmac codec)
      (PqxdhDeploymentNative.logged ((MldsaServerRouting.handler PqxdhRefinement.absBytes sender route read
        (.inl (plaintext, kid))).run state))).run before)) :
    ∃ message current, result.1.1.1 = some message ∧ result.1.1.2.server.peers kid = some current ∧ message.keyId = kid ∧
      Progress hmac peer.kernel current.kernel message ∧ current.identity = peer.identity ∧
      current.metadata = peer.metadata ∧ result.1.1.2.rawAttempts = state.rawAttempts := by
  simp only [MldsaServerRouting.handler, StateT.run, MldsaServerRouting.send, found, bind_pure_comp,
    PqxdhDeploymentNative.logged_map, simulateQ_map, map_apply, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  obtain ⟨message, returned, target, progress, _sender, _ad, raw⟩ := owner_logged_progress hmac codec (sender state.server.metadata)
    (fun _ => none) plaintext ⟨MldsaServerRouting.selected PqxdhRefinement.absBytes kid peer, state.rawAttempts⟩
    nonempty (by simp [MldsaServerRouting.selected]) small available before actual called
  refine ⟨message, {peer with kernel := actual.1.1.2.owner.kernel}, returned, ?_, target, progress, rfl, rfl, raw⟩
  simpa only [Prod.map] using RawCtxServerRouting.putPeer_selected state.server kid peer actual.1.1.2.owner.kernel

/-- The established Beacon route retains its original shell and exact finite send progress. -/
theorem beacon_route_progress {Reader Response : Type} (hmac : HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (read : RawCtxReceive.FrameDecoder)
    (plaintext : Pqxdh.Bytes) (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20)
    (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : ConcreteRatchetKernel) (rawAttempts : Nat)
    (available : kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (before : Primitive)
    (result : ((Option RawCtxSourceSend.Encrypted × PqxdhRecordLiftBeacon.State) × List PqxdhDeploymentNative.Frame) × Primitive)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner.backend hmac codec)
      (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler read (.inl plaintext)).run
        ⟨.established shell kernel, rawAttempts⟩))).run before)) :
    ∃ message current, result.1.1.1 = some message ∧ result.1.1.2.phase = .established shell current ∧ message.keyId = shell.control.server_binding.identity_key_id ∧
      Progress hmac kernel current message ∧ result.1.1.2.rawAttempts = rawAttempts := by
  simp only [PqxdhRecordLiftBeacon.handler, StateT.run, bind_pure_comp,
    PqxdhDeploymentNative.logged_map, simulateQ_map, map_apply, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  obtain ⟨message, returned, target, progress, _sender, _ad, raw⟩ := owner_logged_progress hmac codec shell.identityKeyId read plaintext
    ⟨⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, ()⟩, rawAttempts⟩
    nonempty (by simp) small available before actual called
  exact ⟨message, actual.1.1.2.owner.kernel, returned, rfl, target, progress, raw⟩

#guard_full_output_values send_progress includes [send_receipt, kdf_leaf, RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend.seal_flat, RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordWriter.frame_write]
#guard_full_output_values owner_logged_progress includes [send_progress, PqxdhDeploymentNative.logged_forget]
#guard_full_output_values server_route_progress excludes [RawCtxServerRouting.associatedBytes]


/-- A send-only prefix retains its initial receive state and exact iterated sender chain. -/
def Prefix (hmac : HmacSha512) (initial current : ConcreteRatchetKernel) (count : Nat) : Prop :=
  current.refined.control.send_sequence.val = initial.refined.control.send_sequence.val + count ∧
    current.refined.send_chain = ((fun chain => (interpretedStep
      (RawCtxSourceHkdf.response (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac).source.crypto) chain).chain)^[count]) initial.refined.send_chain ∧
    current.refined.control.receive_sequence = initial.refined.control.receive_sequence ∧
    current.refined.control.receive_cache = initial.refined.control.receive_cache ∧
    current.refined.receive_chain = initial.refined.receive_chain ∧ current.refined.receive_slots = initial.refined.receive_slots

/-- The actual post-Finish kernel is the zero-length prefix, at its existing role offset. -/
theorem prefix_zero (hmac : HmacSha512) (initial : ConcreteRatchetKernel) : Prefix hmac initial initial 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- One actual source receipt extends the exact send-prefix invariant while preserving the peer-facing receive state. -/
theorem prefix_step (hmac : HmacSha512) (initial before after : ConcreteRatchetKernel) (count : Nat)
    (message : RawCtxSourceSend.Encrypted) (prior : Prefix hmac initial before count)
    (step : Progress hmac before after message) : Prefix hmac initial after (count + 1) := by
  obtain ⟨sequence, chain, receive, cache, receiveChain, slots⟩ := prior
  obtain ⟨next, advanced, evolved, receive', cache', receiveChain', slots'⟩ := step
  refine ⟨?_, ?_, receive'.trans receive, cache'.trans cache, receiveChain'.trans receiveChain, slots'.trans slots⟩
  · rw [advanced]
    omega
  · rw [evolved, chain, Function.iterate_succ_apply']

/-- Every prefix strictly before a representable target position still has an available source send counter, including when the target is MAX. -/
theorem prefix_available (hmac : HmacSha512) (initial current : ConcreteRatchetKernel) (count : Nat)
    (target : U64) (prior : Prefix hmac initial current count)
    (beforeTarget : initial.refined.control.send_sequence.val + count < target.val) :
    current.refined.control.send_sequence ≠ core.num.U64.MAX := by
  have upper : target.val ≤ 18446744073709551615 := by scalar_tac
  have maxValue : (core.num.U64.MAX : U64).val = 18446744073709551615 := rfl
  intro exhausted
  have sequence := prior.1
  rw [exhausted, maxValue] at sequence
  omega

/-- Reaching the target's value in a prefix identifies the exact retained machine sequence. -/
theorem prefix_sequence (hmac : HmacSha512) (initial current : ConcreteRatchetKernel) (count : Nat)
    (target : U64) (prior : Prefix hmac initial current count)
    (atTarget : initial.refined.control.send_sequence.val + count = target.val) :
    current.refined.control.send_sequence = target := UScalar.eq_of_val_eq (prior.1.trans atTarget)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.send_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.send_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.kdf_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.kdf_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.tagged_primitives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.tagged_primitives

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.send_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.send_progress

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.owner_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.owner_progress

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.owner_logged_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.owner_logged_progress

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.Progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.Progress

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.server_route_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.server_route_progress

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.beacon_route_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.beacon_route_progress

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.Prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.Prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.prefix_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.prefix_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.prefix_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.prefix_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.prefix_available' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.prefix_available

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.prefix_sequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.prefix_sequence
