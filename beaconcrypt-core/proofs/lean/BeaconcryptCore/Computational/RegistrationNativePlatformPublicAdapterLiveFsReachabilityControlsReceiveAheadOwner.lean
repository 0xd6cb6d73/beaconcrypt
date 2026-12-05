-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRawReceipt
/-! The actual control's stored-owner raw receive, on the actual mixed native backend of the control primitives. Its KDF callback is the fixed functional HKDF of the control source. If the delivered bytes decode to a frame whose sequence lies at most 50 positions after the owner's receive counter, and the owner's skipped-key cache is empty, then every accepted delivery (the owner returns a plaintext) reinstalls a kernel whose skipped-key cache holds every sequence strictly between the old counter and the frame's sequence, each with its message key relative to the old receive chain. Routing, sender pin and associated data of the owner are kept. This holds for every HMAC of the control; acceptance itself is a separate obligation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel (keyAt receive_skipped)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner (backend)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend (Primitive)
local notation "setup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup
variable {Reader Response Metadata : Type}

/-- The fixed functional KDF interpreter of the control source. -/
noncomputable def execute (hmac : HmacSha512) : KdfInterpreter :=
  RawCtxSourceHkdf.response (setup hmac).source.crypto

/-- The receive-program callback of the actual control backend. -/
noncomputable def callback (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response) :=
  (backend hmac codec ∘ₛ RawCtxMixedOwner.receiveAdapter) ∘ₛ RawCtxWholeOwner.adapter

/-- The receive callback answers every KDF request with the control's functional HKDF response and only counts the call. -/
theorem kdf_reply (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (request : SymmetricRatchetKdfRequest) (before : Primitive) :
    (callback hmac codec (.inl request)).run before =
      pure (execute hmac request,
        (({ before.1.1 with native := Function.update before.1.1.native .kdf (before.1.1.native .kdf + 1) }, before.1.2), before.2)) := by
  rfl

/-- Every reached KDF reply of the receive callback is the functional response. -/
theorem kdf_functional (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (request : SymmetricRatchetKdfRequest) (before : Primitive) (reply : RatchetKdfResponse × Primitive)
    (supported : reply ∈ support ((callback hmac codec (.inl request)).run before)) : reply.1 = execute hmac request := by
  rw [kdf_reply, mem_support_pure_iff] at supported
  rw [supported]

/-- An accepted actual raw delivery to a stored owner with an empty skipped-key cache stores every skipped sequence with its relative message key, and keeps the owner's sender pin and associated data. -/
theorem owner_raw_skipped (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (bytes : Pqxdh.Bytes)
    (owner : RawCtxWholeOwner.OwnerState Metadata) (frame : RawCtxReceive.DecodedFrame) (decoded : read bytes = some frame)
    (valid : refined.ValidRefined owner.owner.kernel.refined)
    (empty : owner.owner.kernel.refined.control.receive_cache.len.val = 0)
    (future : owner.owner.kernel.refined.control.receive_sequence.val < frame.sequence.val)
    (gap : frame.sequence.val - owner.owner.kernel.refined.control.receive_sequence.val - 1 ≤ 50)
    (before : Primitive) (result : (core.option.Option RawCtxWholeOwner.Decrypted × RawCtxWholeOwner.OwnerState Metadata) × Primitive)
    (supported : result ∈ support ((simulateQ (backend hmac codec)
      ((RawCtxMixedOwner.ownerImpl sender read (.inr bytes)).run owner)).run before))
    (decrypted : RawCtxWholeOwner.Decrypted) (accepted : result.1.1 = .Some decrypted) :
    result.1.2.owner.expectedSender = owner.owner.expectedSender ∧
      result.1.2.owner.associatedData = owner.owner.associatedData ∧
      ∀ sequence : U64, owner.owner.kernel.refined.control.receive_sequence.val < sequence.val → sequence.val < frame.sequence.val →
        RawCtxProtocolReveals.skippedKey result.1.2.owner.kernel sequence =
          .Some (keyAt (execute hmac) owner.owner.kernel.refined.receive_chain
            (sequence.val - owner.owner.kernel.refined.control.receive_sequence.val - 1)) := by
  have rawSupport : result ∈ support (RawCtxWholeOwner.rawGame
      (backend hmac codec ∘ₛ RawCtxMixedOwner.receiveAdapter) read bytes owner before) := by
    change result ∈ support ((simulateQ (backend hmac codec)
      (simulateQ RawCtxMixedOwner.receiveAdapter ((RawCtxWholeOwner.rawReceive read bytes).run owner))).run before) at supported
    simpa only [RawCtxWholeOwner.rawGame, QueryImpl.simulateQ_compose] using supported
  rcases RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRawReceipt.raw _ read bytes owner before result rawSupport with
    rejected | ⟨frame', _slices, received, _nonempty, decoded', _valid, _parsed, called, same⟩
  · rw [rejected] at accepted
    cases accepted
  · rw [decoded] at decoded'
    cases Option.some.inj decoded'
    subst same
    have opened : received.1.2 = .Some decrypted := accepted
    refine ⟨rfl, rfl, ?_⟩
    exact receive_skipped (execute hmac) (callback hmac codec) (kdf_functional hmac codec) owner.owner.kernel valid empty
      frame.sequence future gap _ before received called decrypted opened

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner.execute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner.execute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner.callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner.callback

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner.kdf_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner.kdf_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner.kdf_functional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner.kdf_functional

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner.owner_raw_skipped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner.owner_raw_skipped
