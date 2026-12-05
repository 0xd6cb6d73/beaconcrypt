-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkRecordCalls

/-! Actual stored-owner record routing keeps the complete storage, primitive, platform and attempted-frame poststate. Every concrete source controller supplies its allowance internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {I KemSK P E Reader Response : Type} {base : OracleSpec I}

/-- This common allowance includes the complete original receive derivation window and raw callback. -/
def recordOwnerCost (caps : RegistrationNativePlatformPublicExternalCaps.Caps) : Nat :=
  52 * (3 * recordBackendCost caps)

private theorem nested_map_cost {ι σ τ A B : Type} {spec : OracleSpec ι}
    (work : StateT σ (StateT τ (OracleComp spec)) A) (transform : A → B)
    (first : σ) (second : τ) (count : Nat)
    (bounded : ((work.run first).run second).IsTotalQueryBound count) :
    (((transform <$> work).run first).run second).IsTotalQueryBound count := by
  simpa only [StateT.run_map, IsTotalQueryBound, isQueryBound_map_iff] using bounded

/-- Empty/raw-invalid refusals and active owner calls retain the complete reached record state. -/
theorem record_owner_cost {Metadata : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (bytesBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound caps.bytes)
    (sender : Std.U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (owner : RawCtxChainOwner.State KernelH Metadata)
    (primitive : PqxdhRecordLiftWorld.Primitive) (before : P × List RawCtxReceive.DecodedFrame) :
    ((((RawCtxChainOwner.ownerImpl (callsH (cellH (P := P)) (nativeBackendH setup codec reserve))
      sender decode query).run owner).run primitive).run before).IsTotalQueryBound (recordOwnerCost caps) := by
  cases query with
  | inl plaintext =>
    simp only [RawCtxChainOwner.ownerImpl, RawCtxChainOwner.sendOwner, StateT.run]
    split_ifs
    · trivial
    · simp only [callsH, bind_pure_comp]
      convert nested_map_cost
        (simulateQ (sendLabelsH cellH (nativeBackendH setup codec reserve))
          (RawCtxChainSend.execute owner.kernel
            ⟨plaintext, owner.expectedSender, sender, owner.associatedData⟩))
        (fun result => (result.2, { owner with kernel := result.1 })) primitive before (recordOwnerCost caps)
        ((record_send_program_cost setup codec reserve caps bytesBound owner.kernel
          ⟨plaintext, owner.expectedSender, sender, owner.associatedData⟩ primitive before).mono
          (show 2 * (3 * recordBackendCost caps) ≤ recordOwnerCost caps by unfold recordOwnerCost; omega)) using 1; rfl
  | inr raw =>
    simp only [RawCtxChainOwner.ownerImpl, RawCtxChainOwner.rawReceive, StateT.run]
    split_ifs
    · trivial
    · cases parsed : decode raw with
      | none => trivial
      | some frame =>
        dsimp only
        split_ifs
        · simp only [callsH, bind_pure_comp]
          convert nested_map_cost
            (simulateQ (receiveLabelsH cellH (nativeBackendH setup codec reserve))
              (RawCtxChainReceive.execute owner.kernel frame.sequence ⟨raw, frame, owner.associatedData⟩))
            (RawCtxChainOwner.publish owner) primitive before (52 * (3 * recordBackendCost caps))
            (record_receive_program_cost setup codec reserve caps bytesBound owner.kernel
              frame.sequence ⟨raw, frame, owner.associatedData⟩ primitive before) using 1 <;> rfl
        · trivial

/-- Stored authenticated AD and full peer-map publication retain the actual owner work at every state. -/
theorem record_server_cost {Metadata PeerMetadata : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (bytesBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound caps.bytes)
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain)
    (storage : RawCtxGenericRoleStorage.ServerState KernelH Metadata PeerMetadata)
    (primitive : PqxdhRecordLiftWorld.Primitive) (before : P × List RawCtxReceive.DecodedFrame) :
    ((((serverRecordH cellH (nativeBackendH setup codec reserve) associatedData sender route decode query).run
      storage).run primitive).run before).IsTotalQueryBound (recordOwnerCost caps) := by
  let operation := RawCtxChainOwner.ownerImpl (Metadata := Unit) (callsH cellH (nativeBackendH setup codec reserve))
  cases query with
  | inl input =>
    simp only [serverRecordH, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, StateT.run]
    cases found : storage.server.peers input.2 with
    | none => trivial
    | some peer =>
      dsimp only
      simp only [bind_pure_comp]
      convert nested_map_cost
        ((operation (sender storage.server.metadata) (fun _ => none) (.inl input.1)).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
            associatedData input.2 peer storage.rawAttempts))
        (fun result => (result.1, (⟨RawCtxGenericServer.putPeer storage.server input.2 peer result.2.kernel,
          result.2.rawAttempts⟩ : RawCtxGenericRoleStorage.ServerState KernelH Metadata PeerMetadata)))
        primitive before (recordOwnerCost caps)
        (record_owner_cost setup codec reserve caps bytesBound _ _ _ _ primitive before) using 1; rfl
  | inr raw =>
    simp only [serverRecordH, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, StateT.run]
    cases routed : route raw with
    | none => trivial
    | some keyId =>
      dsimp only
      cases found : storage.server.peers keyId with
      | none => trivial
      | some peer =>
        dsimp only
        simp only [bind_pure_comp]
        convert nested_map_cost
          ((operation (0#u64) decode (.inr raw)).run
            (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
              associatedData keyId peer storage.rawAttempts))
          (fun result => (result.1, (⟨RawCtxGenericServer.putPeer storage.server keyId peer result.2.kernel,
            result.2.rawAttempts⟩ : RawCtxGenericRoleStorage.ServerState KernelH Metadata PeerMetadata)))
          primitive before (recordOwnerCost caps)
          (record_owner_cost setup codec reserve caps bytesBound _ _ _ _ primitive before) using 1; rfl

/-- Every inactive phase and established Beacon uses its actual stored shell and full reached state. -/
theorem record_beacon_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (bytesBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound caps.bytes)
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (storage : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.State KernelH)
    (primitive : PqxdhRecordLiftWorld.Primitive) (before : P × List RawCtxReceive.DecodedFrame) :
    ((((beaconRecordH cellH (nativeBackendH setup codec reserve) decode query).run storage).run primitive).run
      before).IsTotalQueryBound (recordOwnerCost caps) := by
  cases phase : storage.1 with
  | inactive phase =>
    cases query <;> simp only [beaconRecordH, StateT.run,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler, phase]
    all_goals trivial
  | established shell kernel =>
    simp only [beaconRecordH, StateT.run,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler, phase, bind_pure_comp]
    convert nested_map_cost
      (((RawCtxChainOwner.ownerImpl (callsH cellH (nativeBackendH setup codec reserve)))
        shell.identityKeyId decode query).run
          ⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, (), storage.2⟩)
      (fun result => (result.1, (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase.established
        shell result.2.kernel, result.2.rawAttempts)))
      primitive before (recordOwnerCost caps)
      (record_owner_cost setup codec reserve caps bytesBound _ _ _ _ primitive before) using 1; rfl

/-- Actual Server publication keeps returned storage, primitive counters, platform state and attempted frames. -/
theorem record_server_step_cost {n : Nat} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (bytesBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound caps.bytes)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (world : WorldH n) (before : P) :
    (((serverStepH cellH (nativeBackendH setup codec reserve) route decode query).run world).run before).IsTotalQueryBound
      (recordOwnerCost caps) := by
  cases found : world.server with
  | none => cases query <;> simp only [serverStepH, StateT.run, found] <;> trivial
  | some server =>
    simpa only [serverStepH, StateT.run, found, IsTotalQueryBound, isQueryBound_map_iff] using
      record_server_cost setup codec reserve caps bytesBound PqxdhRefinement.absBytes
        (fun _ => server.sender) route decode query server.records world.primitive (before, [])

/-- Every actual Beacon phase and owner-absence branch retains the reached World and platform state. -/
theorem record_beacon_step_cost {n : Nat} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (bytesBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound caps.bytes)
    (decode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (world : WorldH n) (before : P) :
    (((beaconStepH cellH (nativeBackendH setup codec reserve) decode owner query).run world).run before).IsTotalQueryBound
      (recordOwnerCost caps) := by
  cases found : world.owners[owner]? with
  | none => simp only [beaconStepH, StateT.run, found]; trivial
  | some phase =>
    simpa only [beaconStepH, StateT.run, found, IsTotalQueryBound, isQueryBound_map_iff] using
      record_beacon_cost setup codec reserve caps bytesBound decode query
        (phase, world.ownerRaw owner) world.primitive (before, [])

/-- The complete physical record interface uses the actual route/parser and full returned World at every state. -/
theorem record_world_cost {n : Nat} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (bytesBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound caps.bytes)
    (route : RawCtxServerRouting.SenderDecoder)
    (query : (PqxdhRecordLiftInterface.RecordSpec .O).Domain) (world : WorldH n) (before : P) :
    (((recordClientH setup codec reserve route query).run world).run before).IsTotalQueryBound
      (recordOwnerCost caps) := by
  rcases query with (input | raw) | ⟨owner, plaintext | raw⟩
  · exact record_server_step_cost setup codec reserve caps bytesBound route codec.frameRead (.inl input) world before
  · exact record_server_step_cost setup codec reserve caps bytesBound route codec.frameRead (.inr raw) world before
  · exact record_beacon_step_cost setup codec reserve caps bytesBound codec.frameRead owner (.inl plaintext) world before
  · exact record_beacon_step_cost setup codec reserve caps bytesBound codec.frameRead owner (.inr raw) world before

section FullWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source}

/-- The original public size guard rejects before callbacks or enters the same full-state record operation. -/
theorem guarded_record_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (bytesBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound caps.bytes)
    (route : RawCtxServerRouting.SenderDecoder) (query : (PqxdhRecordLiftInterface.RecordSpec .O).Domain)
    (world : WorldH n) (before : P) :
    (((guardedRecordH setup codec reserve route query).run world).run before).IsTotalQueryBound (recordOwnerCost caps) := by
  simp only [guardedRecordH, StateT.run]
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query)) (shellH world) with
  | some reply => trivial
  | none => exact record_world_cost setup codec reserve caps bytesBound route query world before

/-- Native record publication retains the actual returned World and P and every other reached coordinate. -/
theorem record_work_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (bytesBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound caps.bytes)
    (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : StateH n source P KemSK) :
    ((recordWorkH setup codec reserve route query).run before).IsTotalQueryBound (recordOwnerCost caps) := by
  apply native_work_cost _ (recordOwnerCost caps) _ before
  intro native
  simpa only [StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using
    guarded_record_cost setup codec reserve caps bytesBound route query native.server.world.world native.platform

/-- Actual public Beacon routing and the original current-only masks retain the complete Word at every state. -/
theorem record_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (bytesBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound caps.bytes)
    (route : RawCtxServerRouting.SenderDecoder) (query : (PqxdhRecordLiftInterface.RecordSpec .O).Domain)
    (before : StateH n source P KemSK) :
    ((recordH setup codec reserve route query).run before).IsTotalQueryBound (recordOwnerCost caps) := by
  cases query with
  | inl request =>
    exact finish_native_cost _ (recordOwnerCost caps)
      (fun state => record_work_cost setup codec reserve caps bytesBound route (.inl request) state) before
  | inr request =>
    rcases request with ⟨owner, request⟩
    cases request with
    | inl plaintext =>
      simp only [recordH]
      rw [← Nat.zero_add (recordOwnerCost caps)]
      apply hm_bind_cost getNativeH _ 0 (recordOwnerCost caps) _ _ before
      · intro state
        trivial
      · intro native state
        cases found : native.beacons[owner]? with
        | none => trivial
        | some selected =>
          exact finish_native_cost _ (recordOwnerCost caps)
            (fun current => record_work_cost setup codec reserve caps bytesBound route
              (.inr (selected.worldOwner, .inl plaintext)) current) state
    | inr raw =>
      simp only [recordH]
      rw [← Nat.zero_add (recordOwnerCost caps)]
      apply hm_bind_cost getNativeH _ 0 (recordOwnerCost caps) _ _ before
      · intro state
        trivial
      · intro native state
        cases found : native.beacons[owner]? with
        | none => trivial
        | some selected =>
          exact finish_native_cost _ (recordOwnerCost caps)
            (fun current => record_work_cost setup codec reserve caps bytesBound route
              (.inr (selected.worldOwner, .inr raw)) current) state

end FullWord

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.recordOwnerCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.recordOwnerCost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_owner_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_owner_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_server_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_server_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_beacon_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_beacon_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_server_step_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_server_step_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_beacon_step_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_beacon_step_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_world_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_world_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.guarded_record_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.guarded_record_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_work_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_work_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_owner_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_receive_program_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_send_program_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_server_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_owner_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_beacon_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_owner_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_server_step_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_server_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_beacon_step_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_beacon_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_world_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_server_step_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_beacon_step_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.guarded_record_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_world_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_work_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.guarded_record_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.native_work_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_work_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_native_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.hm_bind_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]
