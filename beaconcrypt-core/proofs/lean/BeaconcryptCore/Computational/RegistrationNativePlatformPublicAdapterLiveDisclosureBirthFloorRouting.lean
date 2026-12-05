-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloor
import BeaconcryptCore.Computational.PqxdhRecordLiftWorld
import BeaconcryptCore.Computational.MldsaServerRouting
import BeaconcryptCore.Computational.PqxdhRecordLiftBeacon
/-! Ordinary Server callbacks preserve a lower bound on every actual peer sending counter, including missing replies, source rejection and stateful writer refusal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRouting
open RawCtxServerRouting
open RawCtxPositionedOwner (Positioned)
variable {S Metadata PeerMetadata : Type}

variable {n : Nat}
variable (impl : QueryImpl RawCtxMixedOwner.NativeSpec (StateT S ProbComp))
def ServerFloor (floor : Nat) (before : Server Metadata PeerMetadata) : Prop :=
  ∀ identifier peer, before.peers identifier = some peer → floor ≤ peer.kernel.refined.control.send_sequence.val

private theorem put (floor : Nat) (before : Server Metadata PeerMetadata)
    (invariant : ServerFloor floor before) (identifier : U64) (peer : Peer PeerMetadata)
    (kernel : ConcreteRatchetKernel) (valid : floor ≤ kernel.refined.control.send_sequence.val) :
    ServerFloor floor (putPeer before identifier peer kernel) := by
  intro other current found
  by_cases equal : other = identifier
  · subst other
    have same : current.kernel = kernel := by
      have foundKernel := congrArg (Functor.map Peer.kernel) found
      simpa [putPeer] using foundKernel.symm
    simpa only [same] using valid
  · exact invariant other current ((putPeer_other before identifier other peer kernel equal).symm.trans found)


theorem server_send (associated : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (floor : Nat) (plaintext : Pqxdh.Bytes) (identifier : U64)
    (before : MldsaServerRouting.ServerState Metadata PeerMetadata) (primitive : S)
    (invariant : ServerFloor floor before.server)
    (result : (Option RawCtxSourceSend.Encrypted × MldsaServerRouting.ServerState Metadata PeerMetadata) × S)
    (supported : result ∈ support ((simulateQ impl
      (MldsaServerRouting.send associated sender plaintext identifier before)).run primitive)) :
    ServerFloor floor result.1.2.server := by
  cases selected : before.server.peers identifier with
  | none =>
    simp only [MldsaServerRouting.send, selected, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst result
    exact invariant
  | some peer =>
    simp only [MldsaServerRouting.send, selected, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨sent, called, rfl⟩ := supported
    exact put floor before.server invariant identifier peer sent.1.2.owner.kernel
      ((invariant identifier peer selected).trans
        (RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloor.owner impl (sender before.server.metadata)
          (fun _ => none) (.inl plaintext) ⟨MldsaServerRouting.selected associated identifier peer, before.rawAttempts⟩
          primitive sent called))


theorem server_receive (associated : PeerMetadata → Pqxdh.Bytes)
    (route : SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (floor : Nat) (bytes : Pqxdh.Bytes)
    (before : MldsaServerRouting.ServerState Metadata PeerMetadata) (primitive : S)
    (invariant : ServerFloor floor before.server)
    (result : (core.option.Option RawCtxWholeOwner.Decrypted × MldsaServerRouting.ServerState Metadata PeerMetadata) × S)
    (supported : result ∈ support ((simulateQ impl
      (MldsaServerRouting.receive associated route decode bytes before)).run primitive)) :
    ServerFloor floor result.1.2.server := by
  cases routed : route bytes with
  | none =>
    simp only [MldsaServerRouting.receive, routed, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst result
    exact invariant
  | some identifier =>
    cases selected : before.server.peers identifier with
    | none =>
      simp only [MldsaServerRouting.receive, routed, selected, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      subst result
      exact invariant
    | some peer =>
      simp only [MldsaServerRouting.receive, routed, selected, simulateQ_bind, simulateQ_pure,
        StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
      obtain ⟨opened, called, rfl⟩ := supported
      exact put floor before.server invariant identifier peer opened.1.2.owner.kernel
        ((invariant identifier peer selected).trans
          (RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloor.owner impl 0#u64 decode (.inr bytes)
            ⟨MldsaServerRouting.selected associated identifier peer, before.rawAttempts⟩ primitive opened called))


theorem server (associated : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (route : SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (floor : Nat) (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : MldsaServerRouting.ServerState Metadata PeerMetadata) (primitive : S)
    (invariant : ServerFloor floor before.server)
    (result : (RawCtxServerMixed.SourceSpec.Range query × MldsaServerRouting.ServerState Metadata PeerMetadata) × S)
    (supported : result ∈ support ((simulateQ impl
      ((MldsaServerRouting.handler associated sender route decode query).run before)).run primitive)) :
    ServerFloor floor result.1.2.server := by
  cases query with
  | inl selected => exact server_send impl associated sender floor selected.1 selected.2 before primitive invariant result supported
  | inr bytes => exact server_receive impl associated route decode floor bytes before primitive invariant result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRouting

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRouting.server_send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRouting.server_send

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRouting.server_receive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRouting.server_receive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRouting.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRouting.server
