-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner
import BeaconcryptCore.Computational.RawCtxPositionCapability
import BeaconcryptCore.Computational.PqxdhServerAuthNegativeControl
/-! Acceptance of a receive-ahead delivery by the actual control owner receive. The control's AEAD seals a plaintext to itself with a zero tag and opens exactly such pairs, so the only gate after framing is the record commitment: the owner recomputes the commitment preimage from its own derived message key, its own associated data, the frame's sequence and sender and the zero tag, and queries the shared commitment cache. If the delivered frame carries a nonempty body, the zero tag and a digest that the shared cache already holds for exactly that preimage (as it does right after the matching seal), every reached outcome of the owner receive returns a plaintext. The frame, sender pin and associated-data checks of the source are explicit hypotheses here; each is an equality the honest run supplies. No primitive or callback success is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel (keyAt open_support)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner (execute callback kdf_reply)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner (backend)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend (Primitive)
local notation "setup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup
variable {Reader Response Metadata : Type}

/-- A receive trace whose KDF callback keeps a state invariant ends in a state with the invariant. -/
theorem trace_invariant {Context Plaintext S : Type} (run : KdfInterpreter)
    (impl : QueryImpl (RawCtxOwnerOracle.ReceiveSpec Context Plaintext) (StateT S ProbComp))
    (keep : S → Prop)
    (kdf : ∀ request state (reply : RatchetKdfResponse × S), keep state → reply ∈ support ((impl (.inl request)).run state) →
      reply.1 = run request ∧ keep reply.2)
    {start final : ReceiveEffect Context} {count : Nat} (trace : ReceiveKdfTrace run start final count)
    (state : S) (kept : keep state) (result : (ConcreteRatchetKernel × core.option.Option Plaintext) × S)
    (supported : result ∈ support ((simulateQ impl (RawCtxOwnerOracle.program start)).run state)) :
    ∃ reached, keep reached ∧ result ∈ support ((simulateQ impl (RawCtxOwnerOracle.program final)).run reached) := by
  induction trace generalizing state with
  | refl => exact ⟨state, kept, supported⟩
  | step pending next final count resumed tail ih =>
      rw [RawCtxOwnerOracle.program, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        mem_support_bind_iff] at supported
      obtain ⟨reply, called, rest⟩ := supported
      obtain ⟨same, keptNext⟩ := kdf pending.request state reply kept called
      have exact : RawCtxOwnerOracle.resume pending reply.1 = next := by
        rw [same]
        exact RustM.ok.inj ((RawCtxOwnerOracle.resume_exact pending (run pending.request)).symm.trans resumed)
      rw [exact] at rest
      exact ih reply.2 keptNext rest

/-- The control AEAD seals every plaintext to itself with the zero tag. -/
theorem seal_identity (hmac : HmacSha512) (key nonce ad plaintext : Pqxdh.Bytes) :
    (setup hmac).source.crypto.aeadSeal key nonce ad plaintext = (plaintext, (List.replicate 16 0)) := rfl

/-- The control AEAD opens a body with the zero tag to itself, under any key, nonce and associated data. -/
theorem open_identity (hmac : HmacSha512) (key nonce ad body : Pqxdh.Bytes) :
    (setup hmac).source.crypto.aeadOpen key nonce ad body (List.replicate 16 0) = some body := by
  have opened := (setup hmac).source.crypto.aead_open_seal key nonce ad body
  rwa [seal_identity] at opened

private theorem state_pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (state : S) : (pure value : StateT S m X) state = pure (value, state) := rfl
private theorem state_lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (state : S) : (StateT.lift work) state = (fun value => (value, state)) <$> work := by
  change (work >>= fun value => pure (value, state)) = _
  rw [bind_pure_comp]

/-- A commitment query whose preimage is already cached returns the cached digest and keeps the cache. -/
theorem hash_hit (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (bytes : Pqxdh.Bytes) (before : Primitive) (digest : CtxRomAuth.CtxDigest)
    (cached : before.1.2 ((), bytes) = some digest)
    (reply : Option Pqxdh.Bytes × Primitive)
    (supported : reply ∈ support ((backend hmac codec (.inr (.inr (.inr (.inl bytes))))).run before)) :
    reply.1 = some digest.toList ∧ reply.2.1.2 = before.1.2 := by
  have leaf := RawCtxMixedShared.shared_hash (setup hmac).source.crypto codec.frameWrite
    (RawCtxSourceHkdf.kdfImpl (setup hmac).source) bytes ((), before.1.2)
  have hit : (CtxRomAuth.ctxRandomOracle ((), bytes)).run before.1.2 = pure (digest, before.1.2) :=
    QueryImpl.withCaching_run_some _ cached
  dsimp only at leaf
  rw [hit, pure_bind] at leaf
  change reply ∈ support ((fun result => (result.1.1, result.1.2, result.2)) <$>
    ((StateT.lift ((PqxdhRecordLiftWorld.primitives (setup hmac) codec (.inr (.inr (.inr (.inl bytes))))).run before.1) :
      StateT Unit ProbComp _).run before.2)) at supported
  unfold PqxdhRecordLiftWorld.primitives PqxdhDeploymentNative.primitives at supported
  dsimp only [StateT.run] at supported leaf
  rw [leaf] at supported
  simp only [simulateQ_pure, state_pure_apply, pure_bind, state_lift_apply, map_pure,
    mem_support_pure_iff] at supported
  exact ⟨by rw [supported], by rw [supported]⟩

/-- The native AEAD opening query returns the functional opening and keeps the cache. -/
theorem open_reply (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (input : RawCtxSourceOpen.BaseInput) (before : Primitive) (reply : Option Pqxdh.Bytes × Primitive)
    (supported : reply ∈ support ((backend hmac codec (.inr (.inr (.inl input)))).run before)) :
    reply.1 = RawCtxSourceOpen.baseOpen (setup hmac).source.crypto input ∧ reply.2.1.2 = before.1.2 := by
  have leaf : (RawCtxMixedShared.sharedImpl (setup hmac).source.crypto codec.frameWrite
      (RawCtxSourceHkdf.kdfImpl (setup hmac).source) (.inr (.inr (.inl input)))).run ((), before.1.2) =
      pure (RawCtxSourceOpen.baseOpen (setup hmac).source.crypto input, ((), before.1.2)) := rfl
  change reply ∈ support ((fun result => (result.1.1, result.1.2, result.2)) <$>
    ((StateT.lift ((PqxdhRecordLiftWorld.primitives (setup hmac) codec (.inr (.inr (.inl input)))).run before.1) :
      StateT Unit ProbComp _).run before.2)) at supported
  unfold PqxdhRecordLiftWorld.primitives PqxdhDeploymentNative.primitives at supported
  dsimp only [StateT.run] at supported leaf
  rw [leaf] at supported
  simp only [simulateQ_pure, state_pure_apply, pure_bind, state_lift_apply, map_pure,
    mem_support_pure_iff] at supported
  exact ⟨by rw [supported], by rw [supported]⟩

/-- The opening services of the control backend, seen from the source opening program. -/
noncomputable def opening (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response) :=
  (backend hmac codec ∘ₛ RawCtxMixedOwner.receiveLift) ∘ₛ RawCtxSourceOpen.openLift

private theorem opening_hash (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (bytes : Pqxdh.Bytes) :
    opening hmac codec (.inl bytes) = backend hmac codec (.inr (.inr (.inr (.inl bytes)))) := by
  simp [opening, QueryImpl.apply_compose, RawCtxSourceOpen.openLift, RawCtxMixedOwner.receiveLift]

private theorem opening_aead (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (input : RawCtxSourceOpen.BaseInput) :
    opening hmac codec (.inr input) = backend hmac codec (.inr (.inr (.inl input))) := by
  simp [opening, QueryImpl.apply_compose, RawCtxSourceOpen.openLift, RawCtxMixedOwner.receiveLift]

/-- The source opening of a frame with a nonempty body, the zero tag and a cached commitment digest returns the body. -/
theorem open_input_accepts (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (input : RawCtxWholeOwner.OpenInput) (body : Pqxdh.Bytes) (digest : CtxRomAuth.CtxDigest) (nonempty : body ≠ [])
    (payload : input.context.frame.payload = body ++ (List.replicate 16 0) ++ digest.toList)
    (width : input.context.associatedData.length = 151) (before : Primitive)
    (cached : before.1.2 ((), Pqxdh.ctxPreimage (RepresentationBridge.absMaterial input.material)
      ⟨input.context.associatedData, input.sequence.val, input.context.frame.sender.val⟩ (List.replicate 16 0)) = some digest)
    (reply : Option Pqxdh.Bytes × Primitive)
    (supported : reply ∈ support ((simulateQ (opening hmac codec) (RawCtxSourceOpen.openInput input)).run before)) :
    reply.1 = some body := by
  have slices := PqxdhServerAuthNegativeControl.fromPayload_honest body (List.replicate 16 0) digest.toList nonempty
    (by simp) (by simp)
  simp only [RawCtxSourceOpen.openInput, payload, slices, width, ↓reduceIte, RawCtxSourceOpen.openSlices,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨hashed, hashCall, rest⟩ := supported
  rw [opening_hash] at hashCall
  obtain ⟨hashEq, _cacheEq⟩ := hash_hit hmac codec _ before digest cached hashed hashCall
  rw [hashEq] at rest
  simp only [↓reduceIte, simulateQ_spec_query] at rest
  rw [opening_aead] at rest
  obtain ⟨opened, _⟩ := open_reply hmac codec _ hashed.2 reply rest
  rw [opened]
  simp only [RawCtxSourceOpen.baseInput]
  rw [RawCtxSourceOpen.baseOpen_combined _ _ _ _ _ _ (by simp), open_identity]

/-- The owner's opening callback, on an opening request with selected source arguments, returns the decrypted frame body. -/
theorem callback_accepts (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (opened : ReceiveOpen RawCtxWholeOwner.OpenContext) (input : RawCtxWholeOwner.OpenInput)
    (selected : RawCtxWholeOwner.arguments opened = some input) (body : Pqxdh.Bytes) (digest : CtxRomAuth.CtxDigest)
    (nonempty : body ≠ []) (payload : input.context.frame.payload = body ++ (List.replicate 16 0) ++ digest.toList)
    (width : input.context.associatedData.length = 151) (before : Primitive)
    (cached : before.1.2 ((), Pqxdh.ctxPreimage (RepresentationBridge.absMaterial input.material)
      ⟨input.context.associatedData, input.sequence.val, input.context.frame.sender.val⟩ (List.replicate 16 0)) = some digest)
    (reply : core.option.Option RawCtxWholeOwner.Decrypted × Primitive)
    (supported : reply ∈ support ((callback hmac codec (.inr opened)).run before)) :
    reply.1 = .Some (RawCtxWholeOwner.decrypted input body) := by
  simp only [callback, QueryImpl.apply_compose, RawCtxWholeOwner.adapter, selected, simulateQ_bind,
    simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    mem_support_pure_iff] at supported
  obtain ⟨inner, called, rfl⟩ := supported
  have composed : simulateQ (backend hmac codec) (RawCtxMixedOwner.receiveAdapter (.inr input)) =
      simulateQ (opening hmac codec) (RawCtxSourceOpen.openInput input) := by
    simp only [QueryImpl.apply_compose, RawCtxMixedOwner.receiveAdapter, RawCtxSourceOpen.nativeAdapter, opening,
      QueryImpl.simulateQ_compose]
  rw [composed] at called
  have accepted := open_input_accepts hmac codec input body digest nonempty payload width before cached inner called
  change RawCtxOwnerResult.mapReply (RawCtxWholeOwner.decrypted input) inner.1 = _
  rw [accepted]
  rfl

private noncomputable def model (run : KdfInterpreter) : Ratchet.Crypto RatchetChain RatchetMaterial Unit Unit Unit where
  kdfChain := fun chain => (interpretedStep run chain).chain
  kdfMsg := fun chain => (interpretedStep run chain).material
  enc := fun _ _ _ => ()
  dec := fun _ _ _ => some ()
  dec_enc := fun _ _ _ => rfl

/-- The commitment preimage the receiver recomputes for a frame at a later sequence: its own derived message key, its associated data, the frame's sequence and sender, and the zero tag. -/
noncomputable def receiverPreimage (hmac : HmacSha512) (chain : RatchetChain) (counter : U64) (ad : Pqxdh.Bytes)
    (sequence sender : U64) : Pqxdh.Bytes :=
  Pqxdh.ctxPreimage (RepresentationBridge.absMaterial (keyAt (execute hmac) chain (sequence.val - counter.val - 1)))
    ⟨ad, sequence.val, sender.val⟩ (List.replicate 16 0)

/-- Every reached outcome of the actual owner raw receive of a well-framed receive-ahead delivery, whose commitment digest is cached for the receiver's recomputed preimage, returns the frame body. -/
theorem owner_raw_accepts (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (bytes : Pqxdh.Bytes) (owner : RawCtxWholeOwner.OwnerState Metadata)
    (nonemptyBytes : bytes.isEmpty = false) (frame : RawCtxReceive.DecodedFrame) (decoded : read bytes = some frame)
    (framed : RawCtxReceive.ValidFrame owner.owner.expectedSender owner.owner.associatedData frame)
    (valid : refined.ValidRefined owner.owner.kernel.refined)
    (empty : owner.owner.kernel.refined.control.receive_cache.len.val = 0)
    (future : owner.owner.kernel.refined.control.receive_sequence.val < frame.sequence.val)
    (gap : frame.sequence.val - owner.owner.kernel.refined.control.receive_sequence.val - 1 ≤ 50)
    (body : Pqxdh.Bytes) (digest : CtxRomAuth.CtxDigest) (nonempty : body ≠ [])
    (payload : frame.payload = body ++ (List.replicate 16 0) ++ digest.toList) (before : Primitive)
    (cached : before.1.2 ((), receiverPreimage hmac owner.owner.kernel.refined.receive_chain
      owner.owner.kernel.refined.control.receive_sequence owner.owner.associatedData frame.sequence frame.sender) = some digest)
    (result : (core.option.Option RawCtxWholeOwner.Decrypted × RawCtxWholeOwner.OwnerState Metadata) × Primitive)
    (supported : result ∈ support ((simulateQ (backend hmac codec)
      ((RawCtxMixedOwner.ownerImpl sender read (.inr bytes)).run owner)).run before)) :
    result.1.1 = .Some ⟨body, frame.sender, frame.sequence⟩ := by
  have rawSupport : result ∈ support (RawCtxWholeOwner.rawGame
      (backend hmac codec ∘ₛ RawCtxMixedOwner.receiveAdapter) read bytes owner before) := by
    change result ∈ support ((simulateQ (backend hmac codec)
      (simulateQ RawCtxMixedOwner.receiveAdapter ((RawCtxWholeOwner.rawReceive read bytes).run owner))).run before) at supported
    simpa only [RawCtxWholeOwner.rawGame, QueryImpl.simulateQ_compose] using supported
  unfold RawCtxWholeOwner.rawGame RawCtxWholeOwner.rawReceive StateT.run at rawSupport
  dsimp only [StateT.run] at rawSupport
  simp only [nonemptyBytes, Bool.false_eq_true, ↓reduceIte, decoded, framed] at rawSupport
  change result ∈ support ((simulateQ (backend hmac codec ∘ₛ RawCtxMixedOwner.receiveAdapter) (do
    let performed ← simulateQ RawCtxWholeOwner.adapter (RawCtxOwnerOracle.receive owner.owner.kernel frame.sequence
      ⟨bytes, frame, owner.owner.associatedData⟩)
    pure (RawCtxWholeOwner.publish owner performed))).run before) at rawSupport
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    mem_support_pure_iff] at rawSupport
  obtain ⟨received, called, same⟩ := rawSupport
  rw [← QueryImpl.simulateQ_compose] at called
  change received ∈ support ((simulateQ (callback hmac codec) _).run before) at called
  -- Admission now needs only the gap bound (a full cache is evicted, not refused); the empty-cache hypothesis is kept so that the statement is unchanged.
  have _admittedWithoutCacheRoom := empty
  obtain ⟨pending, opened, began, trace, relative⟩ := relative_begin_receive_future_trace (model (execute hmac)) (execute hmac)
    owner.owner.kernel (⟨bytes, frame, owner.owner.associatedData⟩ : RawCtxWholeOwner.OpenContext) frame.sequence valid future gap
  have beginEq : RawCtxOwnerOracle.begin owner.owner.kernel frame.sequence
      (⟨bytes, frame, owner.owner.associatedData⟩ : RawCtxWholeOwner.OpenContext) = .ReceiveKdfRequested pending :=
    RustM.ok.inj ((RawCtxOwnerOracle.begin_exact _ _ _).symm.trans began)
  rw [RawCtxOwnerOracle.receive, beginEq] at called
  obtain ⟨reached, keptCache, terminal⟩ := trace_invariant (execute hmac) (callback hmac codec) (fun state => state.1.2 = before.1.2)
    (fun request state reply kept replied => by
      rw [kdf_reply, mem_support_pure_iff] at replied
      rw [replied]
      exact ⟨rfl, kept⟩)
    trace before rfl received called
  obtain ⟨reply, replied, receivedEq⟩ := open_support (callback hmac codec) opened reached received terminal
  have material := relative.material_exact (model (execute hmac)) owner.owner.kernel _ frame.sequence opened
  obtain ⟨_pending, _entry, contextEq, phase, facts⟩ := relative
  have sequenceEq : opened.sequence = .ok frame.sequence := by
    simp [ReceiveOpen.sequence, phase, facts.targetSequence]
  have selected := RawCtxPositionCapability.arguments_exact opened _ frame.sequence _ material sequenceEq contextEq
  have accepted := callback_accepts hmac codec opened _ selected body digest nonempty payload framed.2.2 reached
    (by rw [keptCache]; exact cached) reply replied
  subst same
  rw [receivedEq]
  change (RawCtxOwnerOracle.finish opened reply.1).2 = _
  rw [accepted]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.trace_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.trace_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.seal_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.seal_identity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.open_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.open_identity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.hash_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.hash_hit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.open_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.open_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.opening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.opening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.open_input_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.open_input_accepts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.callback_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.callback_accepts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.receiverPreimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.receiverPreimage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.owner_raw_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept.owner_raw_accepts
