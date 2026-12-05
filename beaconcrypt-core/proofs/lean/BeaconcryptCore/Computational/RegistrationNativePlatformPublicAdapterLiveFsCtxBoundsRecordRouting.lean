-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsRecordControllers
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordRouting

/-! Actual owner, stored-AD Server and physical phase-shell Beacon routing retains full changing storage, frames and Word state. Missing peers, inactive phases and raw rejection are real branches. Controller costs and the supplied plaintext size are transported internally; no native projection inverse is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RawCtxSelectedMessageKey (Slot)
open Component.Records (RecordOwner RecordServer RecordBeacon ownerCalls ownerHandler serverRecords beaconRecords)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata PeerMetadata : Type}

private theorem route_state_map_apply {X Y S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

/-- Every actual owner request enters at most one send seal or one receive opening, with complete returned storage and attempts. -/
theorem record_owner_class (kind : QueryClass)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (sender : Std.U64)
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (owner : RecordOwner Metadata) (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    ((((ownerHandler reserve sender decode query).run owner).run past).run before).IsQueryBoundP (servicePredicate kind)
      (if query.isRight = true then openingCost kind else (match kind with | .raw => 0 | _ => 1)) := by
  cases query with
  | inl plaintext =>
    simp only [ownerHandler, RawCtxChainOwner.ownerImpl, RawCtxChainOwner.sendOwner, StateT.run,
      Sum.isRight_inl, Bool.false_eq_true, ite_false]
    split
    · exact isQueryBoundP_pure (servicePredicate kind) _ _
    · simp only [ownerCalls, bind_pure_comp, route_state_map_apply, isQueryBoundP_map_iff]
      convert record_send_class (n := n) (source := source) (P := P) (KemSK := KemSK) kind
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder reserve owner.kernel
        ⟨plaintext, owner.expectedSender, sender, owner.associatedData⟩ past before using 1 <;> rfl
  | inr raw =>
    simp only [ownerHandler, RawCtxChainOwner.ownerImpl, RawCtxChainOwner.rawReceive, StateT.run,
      Sum.isRight_inr, ite_true]
    split
    · exact isQueryBoundP_pure (servicePredicate kind) _ _
    · cases decode raw with
      | none => exact isQueryBoundP_pure (servicePredicate kind) _ _
      | some frame =>
        dsimp only
        split
        · simpa only [ownerCalls, bind_pure_comp, StateT.run_map, route_state_map_apply, StateT.run, isQueryBoundP_map_iff] using
            record_receive_class kind owner.kernel frame.sequence ⟨raw, frame, owner.associatedData⟩ past before
        · exact isQueryBoundP_pure (servicePredicate kind) _ _

/-- Owner routing forwards exactly the supplied send plaintext; raw branches perform no selected seal. -/
theorem record_owner_fits (maximum : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (sender : Std.U64)
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (fits : match query with | .inl plaintext => plaintext.length ≤ maximum | .inr _ => True)
    (owner : RecordOwner Metadata) (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    ((((ownerHandler reserve sender decode query).run owner).run past).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ maximum) := by
  cases query with
  | inl plaintext =>
    simp only [ownerHandler, RawCtxChainOwner.ownerImpl, RawCtxChainOwner.sendOwner, StateT.run]
    split
    · exact allQueriesSatisfy_pure _ _
    · simpa only [ownerCalls, bind_pure_comp, StateT.run_map, route_state_map_apply, StateT.run, AllQueriesSatisfy, isQueryBound_map_iff] using
        record_send_fits RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder reserve owner.kernel
          ⟨plaintext, owner.expectedSender, sender, owner.associatedData⟩ maximum fits past before
  | inr raw =>
    simp only [ownerHandler, RawCtxChainOwner.ownerImpl, RawCtxChainOwner.rawReceive, StateT.run]
    split
    · exact allQueriesSatisfy_pure _ _
    · cases decode raw with
      | none => exact allQueriesSatisfy_pure _ _
      | some frame =>
        dsimp only
        split
        · simpa only [ownerCalls, bind_pure_comp, StateT.run_map, route_state_map_apply, StateT.run, AllQueriesSatisfy, isQueryBound_map_iff] using
            record_receive_fits owner.kernel frame.sequence ⟨raw, frame, owner.associatedData⟩ maximum past before
        · exact allQueriesSatisfy_pure _ _

/-- Stored peer AD and actual peer-map publication retain the same per-request resource allowance, including routing failures. -/
theorem record_server_class (kind : QueryClass)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (server : RecordServer Metadata PeerMetadata)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    ((((serverRecords reserve associatedData sender route decode query).run server).run past).run before).IsQueryBoundP
      (servicePredicate kind) (if query.isRight = true then openingCost kind else (match kind with | .raw => 0 | _ => 1)) := by
  cases query with
  | inl input =>
    rcases input with ⟨plaintext, kid⟩
    simp only [serverRecords, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, StateT.run,
      Sum.isRight_inl, Bool.false_eq_true, ite_false]
    cases server.server.peers kid with
    | none => exact isQueryBoundP_pure (servicePredicate kind) _ _
    | some peer =>
      simpa only [bind_pure_comp, StateT.run_map, route_state_map_apply, StateT.run, isQueryBoundP_map_iff, Sum.isRight_inl, Bool.false_eq_true, ite_false] using
        record_owner_class kind reserve (sender server.server.metadata) (fun _ => none) (.inl plaintext) _ past before
  | inr raw =>
    simp only [serverRecords, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, StateT.run,
      Sum.isRight_inr, ite_true]
    cases route raw with
    | none => exact isQueryBoundP_pure (servicePredicate kind) _ _
    | some kid =>
      dsimp only
      cases server.server.peers kid with
      | none => exact isQueryBoundP_pure (servicePredicate kind) _ _
      | some peer =>
        simpa only [bind_pure_comp, StateT.run_map, route_state_map_apply, StateT.run, isQueryBoundP_map_iff, Sum.isRight_inr, ite_true] using
          record_owner_class kind reserve (0#u64) decode (.inr raw) _ past before

/-- Server routing keeps the original plaintext unchanged at every entered stored owner. -/
theorem record_server_fits (maximum : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain)
    (fits : match query with | .inl input => input.1.length ≤ maximum | .inr _ => True)
    (server : RecordServer Metadata PeerMetadata) (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    ((((serverRecords reserve associatedData sender route decode query).run server).run past).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ maximum) := by
  cases query with
  | inl input =>
    rcases input with ⟨plaintext, kid⟩
    simp only [serverRecords, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, StateT.run]
    cases server.server.peers kid with
    | none => exact allQueriesSatisfy_pure _ _
    | some peer =>
      simpa only [bind_pure_comp, StateT.run_map, route_state_map_apply, StateT.run, AllQueriesSatisfy, isQueryBound_map_iff] using
        record_owner_fits maximum reserve (sender server.server.metadata) (fun _ => none) (.inl plaintext) fits _ past before
  | inr raw =>
    simp only [serverRecords, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, StateT.run]
    cases route raw with
    | none => exact allQueriesSatisfy_pure _ _
    | some kid =>
      dsimp only
      cases server.server.peers kid with
      | none => exact allQueriesSatisfy_pure _ _
      | some peer =>
        simpa only [bind_pure_comp, StateT.run_map, route_state_map_apply, StateT.run, AllQueriesSatisfy, isQueryBound_map_iff] using
          record_owner_fits maximum reserve (0#u64) decode (.inr raw) trivial _ past before

/-- Every physical Beacon lifecycle value is handled literally; only established owners enter the same bounded callbacks. -/
theorem record_beacon_class (kind : QueryClass)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (beacon : RecordBeacon)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    ((((beaconRecords reserve decode query).run beacon).run past).run before).IsQueryBoundP (servicePredicate kind)
      (if query.isRight = true then openingCost kind else (match kind with | .raw => 0 | _ => 1)) := by
  simp only [beaconRecords, RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler, StateT.run]
  cases beacon.1 with
  | inactive lifecycle => cases query <;> exact isQueryBoundP_pure (servicePredicate kind) _ _
  | established shell kernel =>
    simpa only [bind_pure_comp, StateT.run_map, route_state_map_apply, StateT.run, isQueryBoundP_map_iff] using
      record_owner_class kind reserve shell.identityKeyId decode query _ past before

/-- Established Beacon storage forwards the exact supplied plaintext, while inactive/raw branches add no target bytes. -/
theorem record_beacon_fits (maximum : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain)
    (fits : match query with | .inl plaintext => plaintext.length ≤ maximum | .inr _ => True)
    (beacon : RecordBeacon) (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    ((((beaconRecords reserve decode query).run beacon).run past).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ maximum) := by
  simp only [beaconRecords, RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler, StateT.run]
  cases beacon.1 with
  | inactive lifecycle => cases query <;> exact allQueriesSatisfy_pure _ _
  | established shell kernel =>
    simpa only [bind_pure_comp, StateT.run_map, route_state_map_apply, StateT.run, AllQueriesSatisfy, isQueryBound_map_iff] using
      record_owner_fits maximum reserve shell.identityKeyId decode query fits _ past before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_owner_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_owner_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_owner_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_owner_fits
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_server_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_server_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_server_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_server_fits
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_beacon_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_beacon_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_beacon_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_beacon_fits

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_owner_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_send_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_receive_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_server_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_owner_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_beacon_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_owner_fits,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_send_fits]
