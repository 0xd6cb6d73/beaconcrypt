-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordBeacon
/-! The actual Server record wrapper retains its original opaque route and peer lookups, stored associated data and exact peer-kernel publication. Optional replies, server state, physical attempts, frames and full charged local state remain joint. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata PeerMetadata : Type}

/-- The actual Server input gives the same owner send plaintext or raw receive bytes; peer lookup retains the original target key separately. -/
def recordServerOwnerQuery : RawCtxServerMixed.SourceSpec.Domain → RawCtxMixedOwner.SourceSpec.Domain
  | .inl (plaintext, _) => .inl plaintext
  | .inr raw => .inr raw

/-- The original public peer publication keeps the same server/key/peer and publishes only the returned kernel and raw-attempt count. -/
def recordServerPublish {Reply : Type} (state : Records.RecordServer Metadata PeerMetadata) (keyId : Std.U64)
    (peer : RawCtxGenericRoleStorage.Peer Kernel PeerMetadata) (result : Reply × Records.RecordOwner Unit) :
    Reply × Records.RecordServer Metadata PeerMetadata :=
  (result.1, ⟨RawCtxGenericServer.putPeer state.server keyId peer result.2.kernel, result.2.rawAttempts⟩)

/-- The unconditional actual thin Server step retains its original opaque route, exact selected peer/input and literal publication or missing-peer behavior. -/
theorem record_server_step
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (state : Records.RecordServer Metadata PeerMetadata) :
    (Records.serverRecords (n := n) (source := source) (KemSK := KemSK) reserve associatedData sender route read query).run state =
    (match query with
    | .inl (plaintext, keyId) => match state.server.peers keyId with
      | none => pure (none, state)
      | some peer => recordServerPublish state keyId peer <$>
        (Records.ownerHandler reserve (sender state.server.metadata) (fun _ => none) (.inl plaintext)).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
            associatedData keyId peer state.rawAttempts)
    | .inr raw => match route raw with
      | none => pure (core.option.Option.None, {state with rawAttempts := state.rawAttempts + 1})
      | some keyId => match state.server.peers keyId with
        | none => pure (core.option.Option.None, {state with rawAttempts := state.rawAttempts + 1})
        | some peer => recordServerPublish state keyId peer <$>
          (Records.ownerHandler reserve (0#u64) read (.inr raw)).run
            (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
              associatedData keyId peer state.rawAttempts)) := by
  unfold Records.serverRecords
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive recordServerPublish
  simp only [bind_pure_comp, StateT.run]
  cases query with
  | inl input =>
    rcases input with ⟨plaintext, keyId⟩
    cases peerEq : state.server.peers keyId with
    | none => simp only [peerEq]
    | some peer =>
      simp only [peerEq]
      congr 1
  | inr raw =>
    cases routed : route raw with
    | none => simp only [routed]
    | some keyId =>
      cases peerEq : state.server.peers keyId with
      | none => simp only [routed, peerEq]
      | some peer =>
        simp only [routed, peerEq]
        congr 1


/-- The actual dependent Server reply carrier is mapped by its original send/raw input, without adding a reply tag or runtime conversion. -/
def recordServerReplyViewAt {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (arguments : Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)) :
    (query : RawCtxServerMixed.SourceSpec.Domain) → RawCtxServerMixed.SourceSpec.Range query →
      RecordOwnerReplyAt Kept arguments (recordServerOwnerQuery query)
  | .inl (_, _), reply => reply
  | .inr _, reply => recordOpenReplyViewAt keep arguments reply

/-- The selected peer is computed from the actual send target or the original opaque raw route and actual peer lookup. -/
def recordServerPeer (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (state : Records.RecordServer Metadata PeerMetadata) :
    Option (Std.U64 × RawCtxGenericRoleStorage.Peer Kernel PeerMetadata) :=
  match query with
  | .inl (_, keyId) => (fun peer => (keyId, peer)) <$> state.server.peers keyId
  | .inr raw => match route raw with
    | none => none
    | some keyId => (fun peer => (keyId, peer)) <$> state.server.peers keyId

/-- This intermediate return index uses the actual selected owner and finite receive preparation; final endpoints compute the selection internally. -/
noncomputable def recordServerArgumentsAt
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (associatedData : PeerMetadata → Pqxdh.Bytes)
    (frameDecode : RawCtxReceive.FrameDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (state : Records.RecordServer Metadata PeerMetadata) (before : SlotViewType n source P KemSK)
    (selected : Option (Std.U64 × RawCtxGenericRoleStorage.Peer Kernel PeerMetadata)) :
    Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :=
  match selected with
  | none => none
  | some (keyId, peer) => recordOwnerArguments (source := source) kdf world direction position frameDecode
      (recordServerOwnerQuery query)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
        associatedData keyId peer state.rawAttempts) before

/-- The intermediate selected-peer map keeps the same original owner input, peer publication, attempted frames and complete charged local state. -/
noncomputable def erasedRecordServerFromSelection {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (frameDecode : RawCtxReceive.FrameDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (state : Records.RecordServer Metadata PeerMetadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK)
    (selected : Option (Std.U64 × RawCtxGenericRoleStorage.Peer Kernel PeerMetadata)) :
    OracleComp (ErasedKnownSpec Kept)
      (((RecordOwnerReplyAt Kept
          (recordServerArgumentsAt (source := source) kdf world direction position associatedData frameDecode query state before selected)
          (recordServerOwnerQuery query) × Records.RecordServer Metadata PeerMetadata) ×
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) × SlotViewType n source P KemSK) :=
  match selected with
  | none => match query with
    | .inl _ => pure (((none, state), frames), before)
    | .inr _ => pure (((none, {state with rawAttempts := state.rawAttempts + 1}), frames), before)
  | some (keyId, peer) => match query with
    | .inl (plaintext, _) =>
      (fun result => ((recordServerPublish state keyId peer result.1.1, result.1.2), result.2)) <$>
        erasedRecordOwnerQuery (source := source) keep kdf world stop direction position reserve
          (sender state.server.metadata) (fun _ => none) (.inl plaintext)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
            associatedData keyId peer state.rawAttempts) frames before
    | .inr raw =>
      (fun result => ((recordServerPublish state keyId peer result.1.1, result.1.2), result.2)) <$>
        erasedRecordOwnerQuery (source := source) keep kdf world stop direction position reserve (0#u64) frameDecode (.inr raw)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
            associatedData keyId peer state.rawAttempts) frames before

/-- The actual ideal Server wrapper computes its own original route and peer lookup before selecting the reply map and exact publication. -/
noncomputable def erasedRecordServerQuery {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (state : Records.RecordServer Metadata PeerMetadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    OracleComp (ErasedKnownSpec Kept)
      (((RecordOwnerReplyAt Kept
          (recordServerArgumentsAt (source := source) kdf world direction position associatedData frameDecode query state before
            (recordServerPeer route query state))
          (recordServerOwnerQuery query) × Records.RecordServer Metadata PeerMetadata) ×
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) × SlotViewType n source P KemSK) :=
  erasedRecordServerFromSelection (source := source) keep kdf world stop direction position reserve associatedData sender
    frameDecode query state frames before (recordServerPeer route query state)

/-- The complete actual Server wrapper jointly transports its internally selected dynamic reply, exact server state, all attempted frames, full charged state, counters and replay. -/
theorem record_server_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (state : Records.RecordServer Metadata PeerMetadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let arguments := recordServerArgumentsAt (source := source) kdf world direction position associatedData frameDecode query state
      (slotView direction position before) (recordServerPeer route query state)
    Prod.map
      (Prod.map (Prod.map (Prod.map (recordServerReplyViewAt keep arguments query) id) id) (slotView direction position))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((Records.serverRecords reserve associatedData sender route frameDecode query).run state).run frames).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (erasedRecordServerQuery (source := source) keep kdf world stop direction position reserve associatedData sender route frameDecode query state frames
        (slotView direction position before))).run (next, replay.1, receiveView keep replay.2) := by
  dsimp only [erasedRecordServerQuery]
  generalize selectionEq : recordServerPeer route query state = selected
  cases query with
  | inl input =>
    rcases input with ⟨plaintext, keyId⟩
    rw [record_server_step (source := source)]
    cases peerEq : state.server.peers keyId with
    | none =>
      have current : selected = none := by simpa [recordServerPeer, peerEq] using selectionEq.symm
      clear selectionEq
      subst selected
      simp [peerEq, recordServerArgumentsAt, recordServerOwnerQuery, recordServerReplyViewAt,
        erasedRecordServerFromSelection, RecordOwnerReplyAt, Prod.map]
    | some peer =>
      have current : selected = some (keyId, peer) := by simpa [recordServerPeer, peerEq] using selectionEq.symm
      clear selectionEq
      subst selected
      have mapped := congrArg
        (Functor.map (fun result => (((recordServerPublish state keyId peer result.1.1.1, result.1.1.2), result.1.2), result.2)))
        (record_owner_handler_compiled keep direction position fits decode crypto kdf world stop reserve
          (sender state.server.metadata) (fun _ => none) (.inl plaintext)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
            associatedData keyId peer state.rawAttempts) frames before next replay)
      simp only [peerEq, recordServerArgumentsAt, recordServerOwnerQuery, erasedRecordServerFromSelection]
      simp only [recordOwnerArguments, recordOwnerReplyViewAt, recordServerReplyViewAt,
        StateT.run_map, simulateQ_map, Functor.map_map, Prod.map, recordServerPublish] at mapped ⊢
      simp only [StateT.run, id_eq] at mapped ⊢
      convert mapped using 1 <;> try rfl
      refine (congrArg (fun work => StateT.run work (next, replay.1, receiveView keep replay.2))
          (simulateQ_map (impl := erasedKnownReduction keep decode crypto)
            (erasedRecordOwnerQuery (source := source) keep kdf world stop direction position reserve
              (sender state.server.metadata) (fun _ => none) (.inl plaintext)
              (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
                associatedData keyId peer state.rawAttempts) frames (slotView direction position before))
            (fun result => ((recordServerPublish state keyId peer result.1.1, result.1.2), result.2)))).trans ?_
      exact StateT.run_map _ _ _
  | inr raw =>
    rw [record_server_step (source := source)]
    cases routed : route raw with
    | none =>
      have current : selected = none := by simpa [recordServerPeer, routed] using selectionEq.symm
      clear selectionEq
      subst selected
      simp [routed, recordServerArgumentsAt, recordServerOwnerQuery, recordServerReplyViewAt,
        erasedRecordServerFromSelection, RecordOwnerReplyAt, recordOpenReplyViewAt, Prod.map]
    | some keyId =>
      cases peerEq : state.server.peers keyId with
      | none =>
        have current : selected = none := by simpa [recordServerPeer, routed, peerEq] using selectionEq.symm
        clear selectionEq
        subst selected
        simp [routed, peerEq, recordServerArgumentsAt, recordServerOwnerQuery, recordServerReplyViewAt,
          erasedRecordServerFromSelection, RecordOwnerReplyAt, recordOpenReplyViewAt, Prod.map]
      | some peer =>
        have current : selected = some (keyId, peer) := by simpa [recordServerPeer, routed, peerEq] using selectionEq.symm
        clear selectionEq
        subst selected
        have mapped := congrArg
          (Functor.map (fun result => (((recordServerPublish state keyId peer result.1.1.1, result.1.1.2), result.1.2), result.2)))
          (record_owner_handler_compiled keep direction position fits decode crypto kdf world stop reserve (0#u64) frameDecode (.inr raw)
            (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
              associatedData keyId peer state.rawAttempts) frames before next replay)
        simpa [routed, peerEq, recordServerArgumentsAt, recordServerOwnerQuery, recordServerReplyViewAt,
          erasedRecordServerFromSelection, recordOwnerReplyViewAt,
          StateT.run_map, simulateQ_map, Functor.map_map, Function.comp_def, Prod.map, recordServerPublish] using mapped

/-- The complete actual Server wrapper jointly transports its internally selected dynamic reply, exact server state, all attempted frames, full charged state, counters and replay with the same class-dependent stamp. -/
theorem record_server_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (state : Records.RecordServer Metadata PeerMetadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    let arguments := recordServerArgumentsAt (source := source) kdf world direction position associatedData frameDecode query state
      (slotView direction position before) (recordServerPeer route query state)
    Prod.map
      (Prod.map (Prod.map (Prod.map (recordServerReplyViewAt keep arguments query) id) id) (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((Records.serverRecords reserve associatedData sender route frameDecode query).run state).run frames).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (erasedRecordServerQuery (source := source) keep kdf world stop direction position reserve associatedData sender route frameDecode query state frames
        (slotView direction position before))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  dsimp only [erasedRecordServerQuery]
  generalize selectionEq : recordServerPeer route query state = selected
  cases query with
  | inl input =>
    rcases input with ⟨plaintext, keyId⟩
    rw [record_server_step (source := source)]
    cases peerEq : state.server.peers keyId with
    | none =>
      have current : selected = none := by simpa [recordServerPeer, peerEq] using selectionEq.symm
      clear selectionEq
      subst selected
      simp [peerEq, recordServerArgumentsAt, recordServerOwnerQuery, recordServerReplyViewAt,
        erasedRecordServerFromSelection, RecordOwnerReplyAt, Prod.map]
    | some peer =>
      have current : selected = some (keyId, peer) := by simpa [recordServerPeer, peerEq] using selectionEq.symm
      clear selectionEq
      subst selected
      have mapped := congrArg
        (Functor.map (fun result => (((recordServerPublish state keyId peer result.1.1.1, result.1.1.2), result.1.2), result.2)))
        (record_owner_handler_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop reserve
          (sender state.server.metadata) (fun _ => none) (.inl plaintext)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
            associatedData keyId peer state.rawAttempts) frames before next replay)
      simp only [peerEq, recordServerArgumentsAt, recordServerOwnerQuery, erasedRecordServerFromSelection]
      simp only [recordOwnerArguments, recordOwnerReplyViewAt, recordServerReplyViewAt,
        StateT.run_map, simulateQ_map, Functor.map_map, Prod.map, recordServerPublish] at mapped ⊢
      simp only [StateT.run, id_eq] at mapped ⊢
      convert mapped using 1 <;> try rfl
      refine (congrArg (fun work => StateT.run work (next, replay.1, replay.2.1, receiveView keep replay.2.2))
          (simulateQ_map (impl := erasedStampedKnownReduction keep stamp decode crypto)
            (erasedRecordOwnerQuery (source := source) keep kdf world stop direction position reserve
              (sender state.server.metadata) (fun _ => none) (.inl plaintext)
              (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
                associatedData keyId peer state.rawAttempts) frames (slotView direction position before))
            (fun result => ((recordServerPublish state keyId peer result.1.1, result.1.2), result.2)))).trans ?_
      exact StateT.run_map _ _ _
  | inr raw =>
    rw [record_server_step (source := source)]
    cases routed : route raw with
    | none =>
      have current : selected = none := by simpa [recordServerPeer, routed] using selectionEq.symm
      clear selectionEq
      subst selected
      simp [routed, recordServerArgumentsAt, recordServerOwnerQuery, recordServerReplyViewAt,
        erasedRecordServerFromSelection, RecordOwnerReplyAt, recordOpenReplyViewAt, Prod.map]
    | some keyId =>
      cases peerEq : state.server.peers keyId with
      | none =>
        have current : selected = none := by simpa [recordServerPeer, routed, peerEq] using selectionEq.symm
        clear selectionEq
        subst selected
        simp [routed, peerEq, recordServerArgumentsAt, recordServerOwnerQuery, recordServerReplyViewAt,
          erasedRecordServerFromSelection, RecordOwnerReplyAt, recordOpenReplyViewAt, Prod.map]
      | some peer =>
        have current : selected = some (keyId, peer) := by simpa [recordServerPeer, routed, peerEq] using selectionEq.symm
        clear selectionEq
        subst selected
        have mapped := congrArg
          (Functor.map (fun result => (((recordServerPublish state keyId peer result.1.1.1, result.1.1.2), result.1.2), result.2)))
          (record_owner_handler_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop reserve (0#u64) frameDecode (.inr raw)
            (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
              associatedData keyId peer state.rawAttempts) frames before next replay)
        simpa [routed, peerEq, recordServerArgumentsAt, recordServerOwnerQuery, recordServerReplyViewAt,
          erasedRecordServerFromSelection, recordOwnerReplyViewAt,
          StateT.run_map, simulateQ_map, Functor.map_map, Function.comp_def, Prod.map, recordServerPublish] using mapped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordServerOwnerQuery' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordServerOwnerQuery
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordServerPublish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordServerPublish
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_server_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_server_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordServerReplyViewAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordServerReplyViewAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordServerPeer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordServerPeer
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordServerArgumentsAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordServerArgumentsAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordServerFromSelection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordServerFromSelection
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordServerQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordServerQuery
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_server_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_server_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_server_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_server_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordServerArgumentsAt includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordOwnerArguments,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordServerOwnerQuery]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordServerFromSelection includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordServerPublish,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordOwnerQuery]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordServerQuery includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordServerPeer,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordServerFromSelection]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_server_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_server_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_server_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_server_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
