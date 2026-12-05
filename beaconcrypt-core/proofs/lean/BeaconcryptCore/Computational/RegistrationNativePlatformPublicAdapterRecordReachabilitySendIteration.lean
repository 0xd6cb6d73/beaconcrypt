-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySend
/-! The original ordinary public send loops compile to their actual tagged typed loops. Every supported finite prefix advances exactly the selected sender, retains all receive fields and frames the opposite role; the representable target internally supplies every nonexhaustion condition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux (Progress Prefix prefix_zero prefix_step prefix_available)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySend (server_native_step)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev Peer := RawCtxServerRouting.Peer (Std.Array U8 151#usize)
variable {n : Nat}
attribute [local irreducible] interpretedStep RawCtxSourceHkdf.response
noncomputable def actual (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :
    QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT (Native n × Unit) ProbComp) := fun query state =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation sharedTag hmac created owned query).run state.1).run state.2
noncomputable def serverLoop (kid : U64) (plaintext : Pqxdh.Bytes) : Nat → OracleComp RegistrationNativeRawAdapter.TypedSpec (Option RawCtxSourceSend.Encrypted)
  | 0 => pure none
  | count + 1 => do
      let _ ← serverLoop kid plaintext count
      RegistrationNativeRawAdapter.TypedSpec.query (.inr (.serverSend kid plaintext))
def ServerPrefix (hmac : HmacSha512) (initial : Native n) (kid : U64) (peer : Peer)
    (count : Nat) (current : Native n) : Prop :=
  ∃ server selected, current.server.world.world.1.server = some server ∧ server.records.server.peers kid = some selected ∧
    Prefix hmac peer.kernel selected.kernel count ∧ selected.identity = peer.identity ∧ selected.metadata = peer.metadata ∧
    current.beacons = initial.beacons ∧ current.pool = initial.pool ∧
    current.server.world.world.1.owners = initial.server.world.world.1.owners

theorem server_loop (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (kid : U64) (plaintext : Pqxdh.Bytes)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20)
    (before : Native n) (server : PqxdhRecordLiftWorld.Server)
    (selected : before.server.world.world.1.server = some server) (peer : Peer)
    (found : server.records.server.peers kid = some peer) (target : U64) (count : Nat)
    (limit : peer.kernel.refined.control.send_sequence.val + count ≤ target.val)
    (result : Option RawCtxSourceSend.Encrypted × (Native n × Unit))
    (supported : result ∈ support ((simulateQ (actual sharedTag hmac created owned) (serverLoop kid plaintext count)).run (before, ()))) :
    ServerPrefix hmac before kid peer count result.2.1 ∧
      (count = 0 ∨ ∃ message, result.1 = some message ∧ message.keyId = kid ∧
        message.sequence.val = peer.kernel.refined.control.send_sequence.val + count) := by
  induction count generalizing result with
  | zero =>
      simp only [serverLoop, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      exact ⟨⟨server, peer, selected, found, prefix_zero hmac peer.kernel, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl⟩
  | succ count ih =>
      simp only [serverLoop, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨reply, current, previous⟩, earlier, called⟩ := supported
      obtain ⟨⟨oldServer, oldPeer, selected', found', kept, identity, metadata, owners, pool, worldOwners⟩, _last⟩ :=
        ih (by omega) (reply, (current, previous)) earlier
      have available := prefix_available hmac peer.kernel oldPeer.kernel count target kept (by omega)
      simp only [actual, StateT.run, support_map] at called
      obtain ⟨packet, called, rfl⟩ := called
      obtain ⟨message, newServer, newPeer, returned, installed, stored, targetId, progress, identity', metadata', owners', pool', worldOwners'⟩ :=
        server_native_step sharedTag hmac created owned plaintext nonempty small kid current oldServer selected' oldPeer found' available previous packet called
      have advanced := prefix_step hmac peer.kernel oldPeer.kernel newPeer.kernel count message kept progress
      refine ⟨⟨newServer, newPeer, installed, stored, advanced, identity'.trans identity, metadata'.trans metadata,
        owners'.trans owners, pool'.trans pool, worldOwners'.trans worldOwners⟩, Or.inr ⟨message, returned, targetId, ?_⟩⟩
      rw [← progress.2.1]
      exact advanced.1
noncomputable def beaconLoop (index : Nat) (plaintext : Pqxdh.Bytes) : Nat → OracleComp RegistrationNativeRawAdapter.TypedSpec (Option RawCtxSourceSend.Encrypted)
  | 0 => pure none
  | count + 1 => do
      let _ ← beaconLoop index plaintext count
      RegistrationNativeRawAdapter.TypedSpec.query (.inr (.beaconSend index plaintext))
def BeaconPrefix (hmac : HmacSha512) (initial : Native n) (owner : RegistrationNativeBeaconFrontend.Owner control)
    (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : ConcreteRatchetKernel) (count : Nat) (current : Native n) : Prop :=
  ∃ selected, current.server.world.world.1.owners[owner.worldOwner]? = some (.established shell selected) ∧
    Prefix hmac kernel selected count ∧ current.beacons = initial.beacons ∧ current.pool = initial.pool ∧
    current.server.world.world.1.server = initial.server.world.world.1.server

theorem beacon_loop (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (plaintext : Pqxdh.Bytes)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20) (index : Nat) (before : Native n)
    (owner : RegistrationNativeBeaconFrontend.Owner control) (foundOwner : before.beacons[index]? = some owner)
    (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : ConcreteRatchetKernel)
    (selected : before.server.world.world.1.owners[owner.worldOwner]? = some (.established shell kernel))
    (target : U64) (count : Nat) (limit : kernel.refined.control.send_sequence.val + count ≤ target.val)
    (result : Option RawCtxSourceSend.Encrypted × (Native n × Unit))
    (supported : result ∈ support ((simulateQ (actual sharedTag hmac created owned) (beaconLoop index plaintext count)).run (before, ()))) :
    BeaconPrefix hmac before owner shell kernel count result.2.1 ∧
      (count = 0 ∨ ∃ message current, result.1 = some message ∧
        result.2.1.server.world.world.1.owners[owner.worldOwner]? = some (.established shell current) ∧
        message.keyId = shell.control.server_binding.identity_key_id ∧
        message.sequence = current.refined.control.send_sequence ∧
        message.sequence.val = kernel.refined.control.send_sequence.val + count) := by
  induction count generalizing result with
  | zero =>
    simp only [beaconLoop, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact ⟨⟨kernel, selected, prefix_zero hmac kernel, rfl, rfl, rfl⟩, Or.inl rfl⟩
  | succ count ih =>
    simp only [beaconLoop, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨prior, reached, called⟩ := supported
    obtain ⟨⟨current, installed, kept, beacons, pool, server⟩, _⟩ := ih (by omega) prior reached
    have ownerAt : prior.2.1.beacons[index]? = some owner := by rw [beacons, foundOwner]
    have available := prefix_available hmac kernel current count target kept (by omega)
    simp only [actual, StateT.run, support_map] at called
    obtain ⟨packet, sent, same⟩ := called
    obtain ⟨message, next, returned, stored, targetId, progress, bs, ps, ss⟩ :=
      RegistrationNativePlatformPublicAdapterRecordReachabilitySend.beacon_native_step sharedTag hmac created owned plaintext nonempty small index
        prior.2.1 owner ownerAt shell current installed available prior.2.2 packet sent
    cases same
    exact ⟨⟨next, stored, prefix_step hmac kernel current next count message kept progress,
      bs.trans beacons, ps.trans pool, ss.trans server⟩,
      Or.inr ⟨message, next, returned, stored, targetId, progress.2.1.symm, by
        have advanced := prefix_step hmac kernel current next count message kept progress
        rw [← progress.2.1]
        exact advanced.1⟩⟩

open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core)
noncomputable def publicServerLoop (kid : U64) (plaintext : Slice U8) : Nat → OracleComp (Ordinary .P) (Option RawCtxSourceSend.Encrypted)
  | 0 => pure none
  | count + 1 => do
      let _ ← publicServerLoop kid plaintext count
      (Ordinary .P).query (.inr (.serverSend kid plaintext))
noncomputable def publicBeaconLoop (index : Nat) (plaintext : Slice U8) : Nat → OracleComp (Ordinary .P) (Option RawCtxSourceSend.Encrypted)
  | 0 => pure none
  | count + 1 => do
      let _ ← publicBeaconLoop index plaintext count
      (Ordinary .P).query (.inr (.beaconSend index plaintext))
theorem server_compile (wire : RegistrationNativeWire.Wire) (kid : U64) (plaintext : Slice U8) (count : Nat) :
    RegistrationNativeRawAdapter.compile wire (simulateQ (core .P) (publicServerLoop kid plaintext count)) =
      serverLoop kid (TranscriptAuthParts.absSlice plaintext) count := by
  induction count with
  | zero => simp only [publicServerLoop, serverLoop, simulateQ_pure, RegistrationNativeRawAdapter.compile]
  | succ count ih =>
      simp only [publicServerLoop, serverLoop, simulateQ_bind, simulateQ_spec_query,
        RegistrationNativeRawAdapter.compile, core, simulateQ_map]
      rw [← RegistrationNativeRawAdapter.compile, ih]
      simp only [RegistrationNativeRawAdapter.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
        RegistrationNativePlatformPublicAdapterInterface.nativeCommand]
      apply bind_congr
      intro _
      change (id <$> (RegistrationNativeRawAdapter.TypedSpec.query (.inr (.serverSend kid (TranscriptAuthParts.absSlice plaintext))) :
        OracleComp RegistrationNativeRawAdapter.TypedSpec _)) = _
      exact id_map _
theorem beacon_compile (wire : RegistrationNativeWire.Wire) (index : Nat) (plaintext : Slice U8) (count : Nat) :
    RegistrationNativeRawAdapter.compile wire (simulateQ (core .P) (publicBeaconLoop index plaintext count)) =
      beaconLoop index (TranscriptAuthParts.absSlice plaintext) count := by
  induction count with
  | zero => simp only [publicBeaconLoop, beaconLoop, simulateQ_pure, RegistrationNativeRawAdapter.compile]
  | succ count ih =>
      simp only [publicBeaconLoop, beaconLoop, simulateQ_bind, simulateQ_spec_query,
        RegistrationNativeRawAdapter.compile, core, simulateQ_map]
      rw [← RegistrationNativeRawAdapter.compile, ih]
      simp only [RegistrationNativeRawAdapter.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
        RegistrationNativePlatformPublicAdapterInterface.nativeCommand]
      apply bind_congr
      intro _
      change (id <$> (RegistrationNativeRawAdapter.TypedSpec.query (.inr (.beaconSend index (TranscriptAuthParts.absSlice plaintext))) :
        OracleComp RegistrationNativeRawAdapter.TypedSpec _)) = _
      exact id_map _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.actual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.serverLoop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.serverLoop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.ServerPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.ServerPrefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.server_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.server_loop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.beaconLoop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.beaconLoop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.BeaconPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.BeaconPrefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.beacon_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.beacon_loop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicServerLoop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicServerLoop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicBeaconLoop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicBeaconLoop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.server_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.server_compile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.beacon_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.beacon_compile
