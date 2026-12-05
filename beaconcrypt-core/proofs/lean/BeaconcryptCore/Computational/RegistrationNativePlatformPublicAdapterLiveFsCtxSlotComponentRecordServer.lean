-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordOwner

/-! Actual Server record routing consumes stored authenticated AD and retains every peer, attempt and reached effect. The concrete owner source comparison is supplied internally; no identity-derived AD, peer injectivity or caller callback condition is substituted. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open CtxRomAuth AdaptiveCtxReceive RawCtxMaterialInterpretation
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open RawCtxGenericRoleStorage (mapPeer mapServer ServerState)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata PeerMetadata : Type}
variable {I Reader Response : Type} {base : OracleSpec I}

/-- The complete original Server peer family retains its metadata, routing keys and attempted receives. -/
abbrev RecordServer (Metadata PeerMetadata : Type) := ServerState Kernel Metadata PeerMetadata

/-- The source-only Server map changes just installed material representations, keeping all equal-identity aliases. -/
def mapRecordServer (key : CtxKey) (state : RecordServer Metadata PeerMetadata) :
    ServerState RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH Metadata PeerMetadata :=
  mapServer (mapRefined (RawCtxSelectedMessageKey.interpret key)) state

/-- The actual Server adapter uses stored peer AD, the original sender/header decoders and closed concrete owner calls. -/
noncomputable def serverRecords (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) :
    QueryImpl RawCtxServerMixed.SourceSpec
      (StateT (RecordServer Metadata PeerMetadata) (StateT Frames (ServiceM n source P KemSK))) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
    (ownerHandler reserve) associatedData sender route decode

private theorem mapped_server_peer (key : CtxKey) (state : RecordServer Metadata PeerMetadata) (kid : Std.U64) :
    (mapRecordServer key state).server.peers kid =
      (state.server.peers kid).map (mapPeer (mapRefined (RawCtxSelectedMessageKey.interpret key))) := rfl

/-- Every actual stored-AD send preserves the complete native peer map, optional reply, frames and reached Word as one marginal. Missing peers and failed active writers are handled internally. -/
theorem server_send_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (plaintext : Pqxdh.Bytes) (kid : Std.U64) (state : RecordServer Metadata PeerMetadata)
    (past : Frames) (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (((result.1.1.1.1, mapRecordServer key result.1.1.1.2), result.1.1.2),
        projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send
            (ownerHandler reserve) associatedData sender plaintext kid state).run past).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send
          (RawCtxChainOwner.ownerImpl (nativeOwnerCalls setup codec reserve)) associatedData sender
            plaintext kid (mapRecordServer key state)).run past).run (projectState key ctx.2.cache before)) := by
  dsimp only
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send
  rw [mapped_server_peer]
  cases found : state.server.peers kid with
  | none =>
      simp only [Option.map_none, StateT.run_pure, simulateQ_pure, map_pure]
  | some peer =>
      simp only [Option.map_some, bind_pure_comp, StateT.run_map, simulateQ_map, Functor.map_map]
      have law := owner_query_source setup codec reserve world stop direction ordinal
        (sender state.server.metadata) (fun _ => none) (.inl plaintext)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
            associatedData kid peer state.rawAttempts) past before ctx held
      have wrapped := congrArg (fun work => (fun result =>
        (((result.1.1.1, (⟨RawCtxGenericServer.putPeer
          (mapRecordServer (CellService.keyAt setup.source world (direction, ordinal)) state).server kid
            (mapPeer (mapRefined (RawCtxSelectedMessageKey.interpret
              (CellService.keyAt setup.source world (direction, ordinal)))) peer)
              result.1.1.2.kernel, result.1.1.2.rawAttempts⟩ :
                ServerState RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH Metadata PeerMetadata)),
                  result.1.2), result.2)) <$> work) law
      simp only [Functor.map_map, mapRecordServer, RawCtxGenericServer.put_map, mapRecordOwner] at wrapped ⊢
      exact wrapped

/-- Header-routing failure, absent peers and every admitted raw reply retain original attempts, the SAME stored-AD peer map and complete reached native frame/Word marginal. -/
theorem server_raw_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (associatedData : PeerMetadata → Pqxdh.Bytes) (route : RawCtxServerRouting.SenderDecoder)
    (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes) (state : RecordServer Metadata PeerMetadata)
    (past : Frames) (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (((result.1.1.1.1, mapRecordServer key result.1.1.1.2), result.1.1.2),
        projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive
            (ownerHandler reserve) associatedData route decode raw state).run past).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive
          (RawCtxChainOwner.ownerImpl (nativeOwnerCalls setup codec reserve)) associatedData route decode
            raw (mapRecordServer key state)).run past).run (projectState key ctx.2.cache before)) := by
  dsimp only
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive
  cases routed : route raw with
  | none =>
      simp only [StateT.run_pure, simulateQ_pure, map_pure, mapRecordServer, mapServer]
  | some kid =>
      dsimp only
      rw [mapped_server_peer]
      cases found : state.server.peers kid with
      | none =>
          simp only [Option.map_none, StateT.run_pure, simulateQ_pure, map_pure, mapRecordServer, mapServer]
      | some peer =>
          simp only [Option.map_some, bind_pure_comp, StateT.run_map, simulateQ_map, Functor.map_map]
          have law := owner_query_source setup codec reserve world stop direction ordinal
            (0#u64) decode (.inr raw)
              (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
                associatedData kid peer state.rawAttempts) past before ctx held
          have wrapped := congrArg (fun work => (fun result =>
            (((result.1.1.1, (⟨RawCtxGenericServer.putPeer
              (mapRecordServer (CellService.keyAt setup.source world (direction, ordinal)) state).server kid
                (mapPeer (mapRefined (RawCtxSelectedMessageKey.interpret
                  (CellService.keyAt setup.source world (direction, ordinal)))) peer)
                  result.1.1.2.kernel, result.1.1.2.rawAttempts⟩ :
                    ServerState RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH Metadata PeerMetadata)),
                      result.1.2), result.2)) <$> work) law
          simp only [Functor.map_map, mapRecordServer, RawCtxGenericServer.put_map, mapRecordOwner] at wrapped ⊢
          exact wrapped

private theorem stored_handler_run {K Md Pd : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (operation : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.OwnerOperation K m)
    (associatedData : Pd → Pqxdh.Bytes) (sender : Md → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (state : ServerState K Md Pd) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
      operation associatedData sender route decode query).run state =
      match query with
      | .inl (plaintext, kid) => RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send
          operation associatedData sender plaintext kid state
      | .inr raw => RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive
          operation associatedData route decode raw state := rfl

/-- Every actual stored-AD Server query restores the complete native peer-family/reply/frame/Word marginal, supplying every owner and routing fact internally. -/
theorem server_query_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (state : RecordServer Metadata PeerMetadata)
    (past : Frames) (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (((result.1.1.1.1, mapRecordServer key result.1.1.1.2), result.1.1.2),
        projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((((serverRecords reserve associatedData sender route decode query).run state).run past).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
          (RawCtxChainOwner.ownerImpl (nativeOwnerCalls setup codec reserve)) associatedData sender route decode query).run
            (mapRecordServer key state)).run past).run (projectState key ctx.2.cache before)) := by
  cases query with
  | inl input =>
      exact server_send_source setup codec reserve world stop direction ordinal associatedData sender
        input.1 input.2 state past before ctx held
  | inr raw =>
      exact server_raw_source setup codec reserve world stop direction ordinal associatedData route decode
        raw state past before ctx held

/-- The SAME actual Server query support internally preserves the complete changing Word/CTX Prefix through missing routes/peers and every selected-owner result. No caller callback, admission or poststate condition is supplied. -/
theorem server_query_prefix
    (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (state : RecordServer Metadata PeerMetadata)
    (past : Frames) (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (((RawCtxServerMixed.SourceSpec.Range query × RecordServer Metadata PeerMetadata) × Frames) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((((serverRecords reserve associatedData sender route decode query).run state).run past).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [serverRecords, stored_handler_run] at supported
  cases query with
  | inl input =>
      dsimp only at supported
      unfold RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send at supported
      cases found : state.server.peers input.2 with
      | none =>
          simp only [found, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
          subst result
          exact held
      | some peer =>
          simp only [found, bind_pure_comp, StateT.run_map, simulateQ_map, support_map] at supported
          obtain ⟨actual, reached, rfl⟩ := supported
          exact owner_query_prefix crypto key kdf world stop direction ordinal reserve
            (sender state.server.metadata) (fun _ => none) (.inl input.1)
              (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
                associatedData input.2 peer state.rawAttempts) past before ctx held actual reached
  | inr raw =>
      dsimp only at supported
      unfold RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive at supported
      cases routed : route raw with
      | none =>
          simp only [routed, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
          subst result
          exact held
      | some kid =>
          simp only [routed] at supported
          cases found : state.server.peers kid with
          | none =>
              simp only [found, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
              subst result
              exact held
          | some peer =>
              simp only [found, bind_pure_comp, StateT.run_map, simulateQ_map, support_map] at supported
              obtain ⟨actual, reached, rfl⟩ := supported
              exact owner_query_prefix crypto key kdf world stop direction ordinal reserve
                (0#u64) decode (.inr raw)
                  (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
                    associatedData kid peer state.rawAttempts) past before ctx held actual reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.RecordServer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.RecordServer
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.mapRecordServer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.mapRecordServer
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.serverRecords' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.serverRecords
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_send_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_send_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_raw_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_raw_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_query_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_query_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.mapRecordServer includes [
  BeaconcryptCore.Computational.RawCtxGenericRoleStorage.mapServer,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.serverRecords includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ownerHandler]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_send_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_query_source,
  BeaconcryptCore.Computational.RawCtxGenericServer.put_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_raw_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_query_source,
  BeaconcryptCore.Computational.RawCtxGenericServer.put_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_send_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_raw_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_query_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_query_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.serverRecords excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RawCtxGenericServer.peerAssociatedData]
