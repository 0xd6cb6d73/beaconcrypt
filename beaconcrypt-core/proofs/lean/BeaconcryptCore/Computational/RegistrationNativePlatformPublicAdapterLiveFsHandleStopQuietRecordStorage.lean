-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietRecordLeaves
/-! The actual stored-owner record controllers retain rejection counts, stored AD, all peer/owner fields and reached primitive/platform/frame states. Only their concrete receive/send callback leaves may query the cell service, and those have been internally certified. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
variable {P KemSK E I Reader Response Metadata PeerMetadata : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))

/-- Raw-owner receive retains every empty/decode/frame rejection and real receive callback. -/
theorem raw_owner_quiet (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes)
    (owner : RawCtxChainOwner.State KernelH Metadata) (primitive : PqxdhRecordLiftWorld.Primitive) (state : P × Frames) :
    ((((RawCtxChainOwner.rawReceive (callsH cellH (nativeBackendH setup codec reserve)) decode raw).run owner).run primitive).run state).AllQueriesSatisfy NonReveal := by
  unfold RawCtxChainOwner.rawReceive
  split
  · exact allQueriesSatisfy_pure _ _
  · split
    · exact allQueriesSatisfy_pure _ _
    · dsimp only [StateT.run]
      split
      · exact allQueriesSatisfy_bind (receive_call_quiet setup codec reserve owner.kernel _ _ primitive state)
          (fun _ => allQueriesSatisfy_pure _ _)
      · exact allQueriesSatisfy_pure _ _

/-- Send-owner publication retains the actual advanced kernel on all optional replies. -/
theorem send_owner_quiet (sender : U64) (plaintext : Pqxdh.Bytes)
    (owner : RawCtxChainOwner.State KernelH Metadata) (primitive : PqxdhRecordLiftWorld.Primitive) (state : P × Frames) :
    ((((RawCtxChainOwner.sendOwner (callsH cellH (nativeBackendH setup codec reserve)) sender plaintext).run owner).run primitive).run state).AllQueriesSatisfy NonReveal := by
  unfold RawCtxChainOwner.sendOwner
  split
  · exact allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_bind (send_call_quiet setup codec reserve owner.kernel _ primitive state)
      (fun _ => allQueriesSatisfy_pure _ _)

/-- Both exact owner operation branches use the same source record callbacks. -/
theorem owner_operation_quiet (sender : U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (owner : RawCtxChainOwner.State KernelH Metadata)
    (primitive : PqxdhRecordLiftWorld.Primitive) (state : P × Frames) :
    ((((RawCtxChainOwner.ownerImpl (callsH cellH (nativeBackendH setup codec reserve)) sender decode query).run owner).run primitive).run state).AllQueriesSatisfy NonReveal := by
  cases query with
  | inl plaintext => exact send_owner_quiet setup codec reserve sender plaintext owner primitive state
  | inr raw => exact raw_owner_quiet setup codec reserve decode raw owner primitive state

/-- Actual Beacon storage keeps inactive raw counts and the exact established shell/kernel state. -/
theorem beacon_record_quiet (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (beacon : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.State KernelH)
    (primitive : PqxdhRecordLiftWorld.Primitive) (state : P × Frames) :
    ((((beaconRecordH cellH (nativeBackendH setup codec reserve) decode query).run beacon).run primitive).run state).AllQueriesSatisfy NonReveal := by
  cases query with
  | inl plaintext =>
    unfold beaconRecordH RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler
    dsimp only [StateT.run]
    cases phaseEq : beacon.1 with
    | inactive phase => exact allQueriesSatisfy_pure _ _
    | established shell kernel =>
      exact allQueriesSatisfy_bind (owner_operation_quiet setup codec reserve shell.identityKeyId decode (.inl plaintext) _ primitive state)
        (fun _ => allQueriesSatisfy_pure _ _)
  | inr raw =>
    unfold beaconRecordH RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler
    dsimp only [StateT.run]
    cases phaseEq : beacon.1 with
    | inactive phase => exact allQueriesSatisfy_pure _ _
    | established shell kernel =>
      exact allQueriesSatisfy_bind (owner_operation_quiet setup codec reserve shell.identityKeyId decode (.inr raw) _ primitive state)
        (fun _ => allQueriesSatisfy_pure _ _)

/-- Stored-AD Server send selects its exact existing peer and preserves the reached peer map. -/
theorem stored_send_quiet (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (plaintext : Pqxdh.Bytes) (keyId : U64)
    (server : RawCtxGenericRoleStorage.ServerState KernelH Metadata PeerMetadata)
    (primitive : PqxdhRecordLiftWorld.Primitive) (state : P × Frames) :
    (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send
      (RawCtxChainOwner.ownerImpl (callsH cellH (nativeBackendH setup codec reserve))) associatedData sender plaintext keyId server).run primitive).run state).AllQueriesSatisfy NonReveal := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send
  cases found : server.server.peers keyId with
  | none => exact allQueriesSatisfy_pure _ _
  | some peer =>
    exact allQueriesSatisfy_bind
      (owner_operation_quiet setup codec reserve (sender server.server.metadata) (fun _ => none) (.inl plaintext) _ primitive state)
      (fun _ => allQueriesSatisfy_pure _ _)

/-- Raw Server routing and absent peers retain attempted-read counts before the exact selected operation. -/
theorem stored_receive_quiet (associatedData : PeerMetadata → Pqxdh.Bytes)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes)
    (server : RawCtxGenericRoleStorage.ServerState KernelH Metadata PeerMetadata)
    (primitive : PqxdhRecordLiftWorld.Primitive) (state : P × Frames) :
    (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive
      (RawCtxChainOwner.ownerImpl (callsH cellH (nativeBackendH setup codec reserve))) associatedData route decode raw server).run primitive).run state).AllQueriesSatisfy NonReveal := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive
  cases routed : route raw with
  | none => exact allQueriesSatisfy_pure _ _
  | some keyId =>
    dsimp only
    cases found : server.server.peers keyId with
    | none => exact allQueriesSatisfy_pure _ _
    | some peer =>
      exact allQueriesSatisfy_bind (owner_operation_quiet setup codec reserve 0#u64 decode (.inr raw) _ primitive state)
        (fun _ => allQueriesSatisfy_pure _ _)

/-- Full actual Server storage dispatch retains original stored AD and every primitive/frame effect. -/
theorem server_record_quiet (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain)
    (server : RawCtxGenericRoleStorage.ServerState KernelH Metadata PeerMetadata)
    (primitive : PqxdhRecordLiftWorld.Primitive) (state : P × Frames) :
    ((((serverRecordH cellH (nativeBackendH setup codec reserve) associatedData sender route decode query).run server).run primitive).run state).AllQueriesSatisfy NonReveal := by
  cases query with
  | inl input => exact stored_send_quiet setup codec reserve associatedData sender input.1 input.2 server primitive state
  | inr raw => exact stored_receive_quiet setup codec reserve associatedData route decode raw server primitive state

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.raw_owner_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.raw_owner_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.send_owner_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.send_owner_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.owner_operation_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.owner_operation_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_record_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_record_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stored_send_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stored_send_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stored_receive_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stored_receive_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.server_record_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.server_record_quiet
