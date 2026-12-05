-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordNativeLabels

/-! Original owner and physical storage controllers retain their complete mutable storage and exact reached native primitive/platform/frame effects. Concrete callback transport is supplied internally; no source or statelessness certificate is a caller premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Metadata PeerMetadata : Type}
variable {I Reader Response E : Type} {base : OracleSpec I}

private theorem record_raw_owner_run {K M : Type} {m : Type → Type} [Monad m]
    (calls : RawCtxChainOwner.Calls K m) (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes)
    (owner : RawCtxChainOwner.State K M) :
    (RawCtxChainOwner.rawReceive calls decode raw).run owner =
      if raw.isEmpty then pure (RawCtxChainOwner.publish owner (owner.kernel, .None)) else
      match decode raw with
      | none => pure (RawCtxChainOwner.publish owner (owner.kernel, .None))
      | some frame =>
        if RawCtxReceive.ValidFrame owner.expectedSender owner.associatedData frame then do
          let result ← calls.receive owner.kernel frame.sequence ⟨raw, frame, owner.associatedData⟩
          pure (RawCtxChainOwner.publish owner result)
        else pure (RawCtxChainOwner.publish owner (owner.kernel, .None)) := rfl

private theorem record_send_owner_run {K M : Type} {m : Type → Type} [Monad m]
    (calls : RawCtxChainOwner.Calls K m) (sender : Std.U64) (plain : Pqxdh.Bytes)
    (owner : RawCtxChainOwner.State K M) :
    (RawCtxChainOwner.sendOwner calls sender plain).run owner =
      if plain.isEmpty then pure (none, owner) else (do
        let result ← calls.send owner.kernel ⟨plain, owner.expectedSender, sender, owner.associatedData⟩
        pure (result.2, {owner with kernel := result.1})) := rfl

/-- All raw parser/admission branches and actual owner publication retain the exact original primitive/platform/frame computation, without a caller admission or callback certificate. -/
theorem native_owner_raw_record_work
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes)
    (owner : RawCtxChainOwner.State RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH Metadata) :
    (RawCtxChainOwner.rawReceive (nativeOwnerCalls (n := n) (source := source) setup codec reserve) decode raw).run owner =
      nativeRecordWork ((RawCtxChainOwner.rawReceive (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.callsH
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve)) decode raw).run owner) := by
  rw [record_raw_owner_run, record_raw_owner_run]
  by_cases empty : raw.isEmpty = true
  · simp only [empty, ite_true, native_record_work_pure]
  · simp only [empty, Bool.false_eq_true, ite_false]
    cases decoded : decode raw with
    | none => simp only [native_record_work_pure]
    | some frame =>
      by_cases valid : RawCtxReceive.ValidFrame owner.expectedSender owner.associatedData frame
      · simp only [valid, ite_true, bind_pure_comp, native_record_work_map, nativeOwnerCalls]
        rw [← native_receive_record_work]
      · simp only [valid, ite_false, native_record_work_pure]

/-- Actual native owner sending publishes the SAME returned kernel even when sealing or writing returns None; empty sends remain pure. -/
theorem native_owner_send_record_work
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (plain : Pqxdh.Bytes)
    (owner : RawCtxChainOwner.State RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH Metadata) :
    (RawCtxChainOwner.sendOwner (nativeOwnerCalls (n := n) (source := source) setup codec reserve) sender plain).run owner =
      nativeRecordWork ((RawCtxChainOwner.sendOwner (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.callsH
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve)) sender plain).run owner) := by
  rw [record_send_owner_run, record_send_owner_run]
  by_cases empty : plain.isEmpty = true
  · simp only [empty, ite_true, native_record_work_pure]
  · simp only [empty, Bool.false_eq_true, ite_false, bind_pure_comp, native_record_work_map, nativeOwnerCalls]
    rw [← native_send_record_work]

/-- The concrete complete mixed owner controller is exactly the literal original BOTH-chain owner controller in the full native Word embedding. All local callback laws are internal. -/
theorem native_owner_query_record_work
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (owner : RawCtxChainOwner.State RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH Metadata) :
    (RawCtxChainOwner.ownerImpl (nativeOwnerCalls (n := n) (source := source) setup codec reserve) sender decode query).run owner =
      nativeRecordWork ((RawCtxChainOwner.ownerImpl (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.callsH
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve)) sender decode query).run owner) := by
  cases query with
  | inl plain => exact native_owner_send_record_work setup codec reserve sender plain owner
  | inr raw => exact native_owner_raw_record_work setup codec reserve decode raw owner


private theorem record_stored_handler_run {K Md Pd : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (operation : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.OwnerOperation K m)
    (associatedData : Pd → Pqxdh.Bytes) (sender : Md → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (state : RawCtxGenericRoleStorage.ServerState K Md Pd) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
      operation associatedData sender route decode query).run state =
      match query with
      | .inl (plain, kid) => RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send
          operation associatedData sender plain kid state
      | .inr raw => RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive
          operation associatedData route decode raw state := rfl

/-- Original stored-AD Server routing and full peer-family publication commute with the complete native embedding in every actual branch. No identity-derived AD or caller owner/source law is assumed. -/
theorem native_server_records_record_work
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain)
    (storage : RawCtxGenericRoleStorage.ServerState
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH Metadata PeerMetadata) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
      (RawCtxChainOwner.ownerImpl (nativeOwnerCalls (n := n) (source := source) setup codec reserve))
        associatedData sender route decode query).run storage =
      nativeRecordWork ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverRecordH
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve)
          associatedData sender route decode query).run storage) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverRecordH,
    record_stored_handler_run, record_stored_handler_run]
  cases query with
  | inl input =>
    rcases input with ⟨plain, kid⟩
    dsimp only
    unfold RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send
    cases found : storage.server.peers kid with
    | none => simp only [native_record_work_pure]
    | some peer =>
      simp only [bind_pure_comp, native_record_work_map]
      rw [← native_owner_query_record_work]
  | inr raw =>
    dsimp only
    unfold RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive
    cases routed : route raw with
    | none => simp only [native_record_work_pure]
    | some kid =>
      dsimp only
      cases found : storage.server.peers kid with
      | none => simp only [native_record_work_pure]
      | some peer =>
        simp only [bind_pure_comp, native_record_work_map]
        rw [← native_owner_query_record_work]

private theorem record_beacon_handler_run {K : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (operation : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.OwnerOperation K m)
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.State K) :
    (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler operation decode query).run before =
      (match before.1 with
      | .inactive _ => match query with
          | .inl _ => pure (none, before)
          | .inr _ => pure (.None, (before.1, before.2 + 1))
      | .established shell kernel => do
          let result ← (operation shell.identityKeyId decode query).run
            ⟨kernel, shell.control.server_binding.identity_key_id,
              PqxdhRefinement.absBytes shell.associatedData, (), before.2⟩
          pure (result.1, (.established shell result.2.kernel, result.2.rawAttempts))) := rfl

/-- The complete physical Beacon phase-shell controller retains every inactive payload, attempted receive and actual established owner publication in the exact original native embedding. -/
theorem native_beacon_records_record_work
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (storage : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.State
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH) :
    (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler
      (RawCtxChainOwner.ownerImpl (nativeOwnerCalls (n := n) (source := source) setup codec reserve)) decode query).run storage =
      nativeRecordWork ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRecordH
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve) decode query).run storage) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRecordH,
    record_beacon_handler_run, record_beacon_handler_run]
  rcases storage with ⟨phase, attempts⟩
  cases phase with
  | inactive value => cases query <;> simp only [native_record_work_pure]
  | established shell kernel =>
    simp only [bind_pure_comp, native_record_work_map]
    rw [← native_owner_query_record_work]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_owner_raw_record_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_owner_raw_record_work
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_owner_send_record_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_owner_send_record_work
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_owner_query_record_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_owner_query_record_work
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_server_records_record_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_server_records_record_work
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_beacon_records_record_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_beacon_records_record_work

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_owner_raw_record_work includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_receive_record_work,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_owner_send_record_work includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_send_record_work,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_owner_query_record_work includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_owner_raw_record_work,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_owner_send_record_work]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_server_records_record_work includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_owner_query_record_work,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_beacon_records_record_work includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_owner_query_record_work,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_map]
