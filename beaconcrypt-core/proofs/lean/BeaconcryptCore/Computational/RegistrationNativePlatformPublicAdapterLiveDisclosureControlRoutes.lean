-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner
import BeaconcryptCore.Computational.MldsaServerRouting
import BeaconcryptCore.Computational.PqxdhRecordLiftBeacon
/-! Both actual stored routing controllers retain their complete source owner/journal state while forwarding the small successful control sends. Server AD comes from the selected stored peer and Beacon AD from its established shell. No field is recomputed from an identity or supplied as a whole-run equality. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRoutes
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner (backend owner_logged)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend (Primitive)
variable {Reader Response : Type}
abbrev AD := Std.Array U8 151#usize

private theorem map_apply {S A B : Type} (observe : A → B) (work : StateT S ProbComp A) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- The literal stored-AD Server send updates the same peer and preserves its identity, metadata and raw-attempt counter. -/
theorem server (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (sender : Unit → U64) (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (plaintext : Pqxdh.Bytes) (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20)
    (kid : U64) (state : RawCtxServerRouting.State Unit AD)
    (peer : RawCtxServerRouting.Peer AD) (found : state.server.peers kid = some peer)
    (available : peer.kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (before : Primitive)
    (result : ((Option RawCtxSourceSend.Encrypted × RawCtxServerRouting.State Unit AD) × List PqxdhDeploymentNative.Frame) × Primitive)
    (supported : result ∈ support ((simulateQ (backend hmac codec) (PqxdhDeploymentNative.logged
      ((MldsaServerRouting.handler PqxdhRefinement.absBytes sender route read (.inl (plaintext, kid))).run state))).run before)) :
    ∃ message current, result.1.1.1 = some message ∧ result.1.1.2.server.peers kid = some current ∧
      current.kernel.refined.control.send_sequence.val = peer.kernel.refined.control.send_sequence.val + 1 ∧
      current.identity = peer.identity ∧ current.metadata = peer.metadata ∧ result.1.1.2.rawAttempts = state.rawAttempts := by
  simp only [MldsaServerRouting.handler, StateT.run, MldsaServerRouting.send, found, bind_pure_comp,
    PqxdhDeploymentNative.logged_map, simulateQ_map, map_apply, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  obtain ⟨message, returned, sequence, _sender, _ad, raw⟩ := owner_logged hmac codec (sender state.server.metadata)
    (fun _ => none) plaintext ⟨MldsaServerRouting.selected PqxdhRefinement.absBytes kid peer, state.rawAttempts⟩
    nonempty (by simp [MldsaServerRouting.selected]) small available before actual called
  refine ⟨message, {peer with kernel := actual.1.1.2.owner.kernel}, returned, ?_, sequence, rfl, rfl, raw⟩
  simpa only [Prod.map] using RawCtxServerRouting.putPeer_selected state.server kid peer actual.1.1.2.owner.kernel

/-- The actual established Beacon dispatch uses its stored shell and returns the same successful source owner state with every attempted frame. -/
theorem beacon (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (read : RawCtxReceive.FrameDecoder) (plaintext : Pqxdh.Bytes)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20)
    (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : ConcreteRatchetKernel) (rawAttempts : Nat)
    (available : kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (before : Primitive)
    (result : ((Option RawCtxSourceSend.Encrypted × PqxdhRecordLiftBeacon.State) × List PqxdhDeploymentNative.Frame) × Primitive)
    (supported : result ∈ support ((simulateQ (backend hmac codec) (PqxdhDeploymentNative.logged
      ((PqxdhRecordLiftBeacon.handler read (.inl plaintext)).run ⟨.established shell kernel, rawAttempts⟩))).run before)) :
    ∃ message current, result.1.1.1 = some message ∧ result.1.1.2.phase = .established shell current ∧
      current.refined.control.send_sequence.val = kernel.refined.control.send_sequence.val + 1 ∧
      result.1.1.2.rawAttempts = rawAttempts := by
  simp only [PqxdhRecordLiftBeacon.handler, StateT.run, bind_pure_comp,
    PqxdhDeploymentNative.logged_map, simulateQ_map, map_apply, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  obtain ⟨message, returned, sequence, _sender, _ad, raw⟩ := owner_logged hmac codec shell.identityKeyId read plaintext
    ⟨⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, ()⟩, rawAttempts⟩
    nonempty (by simp) small available before actual called
  exact ⟨message, actual.1.1.2.owner.kernel, returned, rfl, sequence, raw⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRoutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRoutes.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRoutes.server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRoutes.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRoutes.beacon
