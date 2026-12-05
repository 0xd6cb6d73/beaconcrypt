-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner
import BeaconcryptCore.Computational.MldsaServerRouting
import BeaconcryptCore.Computational.PqxdhRecordLiftBeacon
/-! The actual ML-aware assigned-peer Server routing and actual minimal Beacon phase handler preserve each enrolled root-relative stream under arbitrary source replies. Populated authenticated associated data, complete maps, phases, counters and shared primitive state remain present. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRouting
open RawCtxServerRouting
open RawCtxPositionedOwner (Positioned)
variable {S Metadata PeerMetadata : Type}
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
variable (impl : QueryImpl RawCtxMixedOwner.NativeSpec (StateT S ProbComp))
variable (kdf : ∀ request before reply after,
  (reply, after) ∈ support ((impl (.inl request)).run before) →
  reply = RawCtxSourceHkdf.response source.crypto request)

def ServerPositioned (origins : U64 → RatchetChain × RatchetChain) (before : Server Metadata PeerMetadata) : Prop :=
  ∀ identifier peer, before.peers identifier = some peer →
    Positioned source.crypto (origins identifier).1 (origins identifier).2 peer.kernel

/-- Inserting the source-updated selected kernel preserves every earlier registered peer's origin. -/
theorem put (origins : U64 → RatchetChain × RatchetChain) (before : Server Metadata PeerMetadata)
    (invariant : ServerPositioned source origins before) (identifier : U64) (peer : Peer PeerMetadata)
    (kernel : ConcreteRatchetKernel) (positioned : Positioned source.crypto (origins identifier).1 (origins identifier).2 kernel) :
    ServerPositioned source origins (putPeer before identifier peer kernel) := by
  intro other selected present
  by_cases same : other = identifier
  · simp only [same, putPeer_selected, Option.some.injEq] at present
    simpa only [same, ← present] using positioned
  · exact invariant other selected ((putPeer_other before identifier other peer kernel same).symm.trans present)

include kdf in
/-- The literal Server send uses its authenticated peer metadata and retains all root-relative positions on either optional writer result. -/
theorem server_send (associated : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (origins : U64 → RatchetChain × RatchetChain) (plaintext : Pqxdh.Bytes) (identifier : U64)
    (before : MldsaServerRouting.ServerState Metadata PeerMetadata) (primitive : S)
    (invariant : ServerPositioned source origins before.server)
    (result : (Option RawCtxSourceSend.Encrypted × MldsaServerRouting.ServerState Metadata PeerMetadata) × S)
    (supported : result ∈ support ((simulateQ impl
      (MldsaServerRouting.send associated sender plaintext identifier before)).run primitive)) :
    ServerPositioned source origins result.1.2.server := by
  cases selected : before.server.peers identifier with
  | none =>
    simp only [MldsaServerRouting.send, selected, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst result
    exact invariant
  | some peer =>
    simp only [MldsaServerRouting.send, selected, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨sent, called, rfl⟩ := supported
    apply put source origins before.server invariant identifier peer sent.1.2.owner.kernel
    exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner.interpreted source impl kdf
      (origins identifier).1 (origins identifier).2 (sender before.server.metadata) (fun _ => none)
      (.inl plaintext) ⟨MldsaServerRouting.selected associated identifier peer, before.rawAttempts⟩ primitive
      (invariant identifier peer selected) sent called

include kdf in
/-- Every actual Server raw routing branch retains the complete root map; a selected opening preserves that peer's source positions. -/
theorem server_receive (associated : PeerMetadata → Pqxdh.Bytes)
    (route : SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (origins : U64 → RatchetChain × RatchetChain) (bytes : Pqxdh.Bytes)
    (before : MldsaServerRouting.ServerState Metadata PeerMetadata) (primitive : S)
    (invariant : ServerPositioned source origins before.server)
    (result : (core.option.Option RawCtxWholeOwner.Decrypted × MldsaServerRouting.ServerState Metadata PeerMetadata) × S)
    (supported : result ∈ support ((simulateQ impl
      (MldsaServerRouting.receive associated route decode bytes before)).run primitive)) :
    ServerPositioned source origins result.1.2.server := by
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
      apply put source origins before.server invariant identifier peer opened.1.2.owner.kernel
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner.interpreted source impl kdf
        (origins identifier).1 (origins identifier).2 (0#u64) decode (.inr bytes)
        ⟨MldsaServerRouting.selected associated identifier peer, before.rawAttempts⟩ primitive
        (invariant identifier peer selected) opened called

include kdf in
/-- Both concrete Server callback classes preserve every enrolled peer's root-relative position invariant. -/
theorem server (associated : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (route : SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (origins : U64 → RatchetChain × RatchetChain) (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : MldsaServerRouting.ServerState Metadata PeerMetadata) (primitive : S)
    (invariant : ServerPositioned source origins before.server)
    (result : (RawCtxServerMixed.SourceSpec.Range query × MldsaServerRouting.ServerState Metadata PeerMetadata) × S)
    (supported : result ∈ support ((simulateQ impl
      ((MldsaServerRouting.handler associated sender route decode query).run before)).run primitive)) :
    ServerPositioned source origins result.1.2.server := by
  cases query with
  | inl selected => exact server_send source impl kdf associated sender origins selected.1 selected.2 before primitive invariant result supported
  | inr bytes => exact server_receive source impl kdf associated route decode origins bytes before primitive invariant result supported

def BeaconPositioned (origins : RatchetChain × RatchetChain) (before : PqxdhRecordLiftBeacon.State) : Prop :=
  match before.phase with
  | .inactive _ => True
  | .established _ kernel => Positioned source.crypto origins.1 origins.2 kernel

include kdf in
/-- The literal phase-guarded Beacon handler preserves the same root through every actual send/raw receive; inactive owners have no invented kernel. -/
theorem beacon (decode : RawCtxReceive.FrameDecoder) (origins : RatchetChain × RatchetChain)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (before : PqxdhRecordLiftBeacon.State) (primitive : S)
    (invariant : BeaconPositioned source origins before)
    (result : (RawCtxMixedOwner.SourceSpec.Range query × PqxdhRecordLiftBeacon.State) × S)
    (supported : result ∈ support ((simulateQ impl ((PqxdhRecordLiftBeacon.handler decode query).run before)).run primitive)) :
    BeaconPositioned source origins result.1.2 := by
  cases phase : before.phase with
  | inactive tag =>
    simp only [PqxdhRecordLiftBeacon.handler, StateT.run, phase, simulateQ_pure] at supported
    change result ∈ support (pure (PqxdhRecordLiftBeacon.rejected query before, primitive) : ProbComp _) at supported
    rw [mem_support_pure_iff] at supported
    subst result
    cases query <;> simp [BeaconPositioned, PqxdhRecordLiftBeacon.rejected, phase]
  | established shell kernel =>
    have positioned : Positioned source.crypto origins.1 origins.2 kernel := by
      simpa only [BeaconPositioned, phase] using invariant
    simp only [PqxdhRecordLiftBeacon.handler, StateT.run, phase, simulateQ_bind, simulateQ_pure] at supported
    change result ∈ support ((do
      let updated ← (simulateQ impl ((RawCtxMixedOwner.ownerImpl shell.identityKeyId decode query).run
        ⟨⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, ()⟩,
          before.rawAttempts⟩)).run primitive
      pure ((updated.1.1, (⟨.established shell updated.1.2.owner.kernel, updated.1.2.rawAttempts⟩ : PqxdhRecordLiftBeacon.State)), updated.2)) : ProbComp _) at supported
    simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨updated, called, rfl⟩ := supported
    exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner.interpreted source impl kdf
      origins.1 origins.2 shell.identityKeyId decode query
      ⟨⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, ()⟩, before.rawAttempts⟩
      primitive positioned updated called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRouting

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRouting.put' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRouting.put

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRouting.server_send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRouting.server_send

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRouting.server_receive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRouting.server_receive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRouting.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRouting.server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRouting.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRouting.beacon
