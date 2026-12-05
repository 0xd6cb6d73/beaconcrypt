-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRouting
import BeaconcryptCore.Computational.PqxdhRecordLiftWorld
import BeaconcryptCore.Computational.MldsaServerRouting
import BeaconcryptCore.Computational.PqxdhRecordLiftBeacon
/-! Ordinary record operations preserve arbitrary established-slot coverage. No new peer identifier or established Beacon can appear through an ordinary callback, independently of primitive replies. -/open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage
open RawCtxServerRouting
open RawCtxPositionedOwner (Positioned)
variable {S Metadata PeerMetadata : Type}

variable {n : Nat}
variable (impl : QueryImpl RawCtxMixedOwner.NativeSpec (StateT S ProbComp))
def ServerCovered (allowed : U64 → Prop) (before : Server Metadata PeerMetadata) : Prop :=
  ∀ identifier peer, before.peers identifier = some peer → allowed identifier

def BeaconCovered (allowed : Prop) (before : PqxdhRecordLiftBeacon.State) : Prop :=
  match before.phase with
  | .inactive _ => True
  | .established _ _ => allowed

def CoveredWorld (serverAllowed : U64 → Prop) (beaconAllowed : Nat → Prop)
    (before : PqxdhRecordLiftWorld.State n) : Prop :=
  (∀ server, before.server = some server → ServerCovered serverAllowed server.records.server) ∧
  ∀ owner shell kernel, before.owners[owner]? = some (.established shell kernel) → beaconAllowed owner

private theorem put (allowed : U64 → Prop) (before : Server Metadata PeerMetadata)
    (invariant : ServerCovered allowed before) (identifier : U64) (peer : Peer PeerMetadata)
    (selected : before.peers identifier = some peer) (kernel : ConcreteRatchetKernel) :
    ServerCovered allowed (putPeer before identifier peer kernel) := by
  intro other current found
  by_cases equal : other = identifier
  · subst other
    exact invariant identifier peer selected
  · exact invariant other current ((putPeer_other before identifier other peer kernel equal).symm.trans found)


theorem server_send (associated : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (allowed : U64 → Prop) (plaintext : Pqxdh.Bytes) (identifier : U64)
    (before : MldsaServerRouting.ServerState Metadata PeerMetadata) (primitive : S)
    (invariant : ServerCovered allowed before.server)
    (result : (Option RawCtxSourceSend.Encrypted × MldsaServerRouting.ServerState Metadata PeerMetadata) × S)
    (supported : result ∈ support ((simulateQ impl
      (MldsaServerRouting.send associated sender plaintext identifier before)).run primitive)) :
    ServerCovered allowed result.1.2.server := by
  cases selected : before.server.peers identifier with
  | none =>
    simp only [MldsaServerRouting.send, selected, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst result
    exact invariant
  | some peer =>
    simp only [MldsaServerRouting.send, selected, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨sent, called, rfl⟩ := supported
    exact put allowed before.server invariant identifier peer selected sent.1.2.owner.kernel


theorem server_receive (associated : PeerMetadata → Pqxdh.Bytes)
    (route : SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (allowed : U64 → Prop) (bytes : Pqxdh.Bytes)
    (before : MldsaServerRouting.ServerState Metadata PeerMetadata) (primitive : S)
    (invariant : ServerCovered allowed before.server)
    (result : (core.option.Option RawCtxWholeOwner.Decrypted × MldsaServerRouting.ServerState Metadata PeerMetadata) × S)
    (supported : result ∈ support ((simulateQ impl
      (MldsaServerRouting.receive associated route decode bytes before)).run primitive)) :
    ServerCovered allowed result.1.2.server := by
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
      exact put allowed before.server invariant identifier peer selected opened.1.2.owner.kernel


theorem server (associated : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (route : SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (allowed : U64 → Prop) (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : MldsaServerRouting.ServerState Metadata PeerMetadata) (primitive : S)
    (invariant : ServerCovered allowed before.server)
    (result : (RawCtxServerMixed.SourceSpec.Range query × MldsaServerRouting.ServerState Metadata PeerMetadata) × S)
    (supported : result ∈ support ((simulateQ impl
      ((MldsaServerRouting.handler associated sender route decode query).run before)).run primitive)) :
    ServerCovered allowed result.1.2.server := by
  cases query with
  | inl selected => exact server_send impl associated sender allowed selected.1 selected.2 before primitive invariant result supported
  | inr bytes => exact server_receive impl associated route decode allowed bytes before primitive invariant result supported

theorem beacon (decode : RawCtxReceive.FrameDecoder) (allowed : Prop)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (before : PqxdhRecordLiftBeacon.State) (primitive : S)
    (invariant : BeaconCovered allowed before)
    (result : (RawCtxMixedOwner.SourceSpec.Range query × PqxdhRecordLiftBeacon.State) × S)
    (supported : result ∈ support ((simulateQ impl ((PqxdhRecordLiftBeacon.handler decode query).run before)).run primitive)) :
    BeaconCovered allowed result.1.2 := by
  cases phase : before.phase with
  | inactive tag =>
    simp only [PqxdhRecordLiftBeacon.handler, StateT.run, phase, simulateQ_pure] at supported
    change result ∈ support (pure (PqxdhRecordLiftBeacon.rejected query before, primitive) : ProbComp _) at supported
    rw [mem_support_pure_iff] at supported
    subst result
    cases query <;> simp [BeaconCovered, PqxdhRecordLiftBeacon.rejected, phase]
  | established shell kernel =>
    simp only [PqxdhRecordLiftBeacon.handler, StateT.run, phase, simulateQ_bind, simulateQ_pure] at supported
    change result ∈ support ((do
      let updated ← (simulateQ impl ((RawCtxMixedOwner.ownerImpl shell.identityKeyId decode query).run
        ⟨⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, ()⟩,
          before.rawAttempts⟩)).run primitive
      pure ((updated.1.1, (⟨.established shell updated.1.2.owner.kernel, updated.1.2.rawAttempts⟩ : PqxdhRecordLiftBeacon.State)), updated.2)) : ProbComp _) at supported
    simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨updated, called, rfl⟩ := supported
    simpa only [BeaconCovered, phase] using invariant

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage.server_send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage.server_send
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage.server_receive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage.server_receive
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage.server
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage.beacon
