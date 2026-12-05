-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceOwnerRecords

/-! The actual storage callbacks retain native private coordinates on their same full returned states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A E Metadata : Type}

/-- Full storage/frame/service-state simulation composes local actual native-coordinate frames. -/
theorem record_storage_owner_provider_program {ι S T : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (StateT S (StateT T (ServiceM n source P KemSK))))
    (frames : ∀ query storage localState before result,
      result ∈ support ((((implementation query).run storage).run localState).run before) →
      result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1)
    (work : OracleComp spec A) (storage : S) (localState : T) (before : State n source P KemSK)
    (result : ((A × S) × T) × State n source P KemSK)
    (supported : result ∈ support ((((simulateQ implementation work).run storage).run localState).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  induction work using OracleComp.inductionOn generalizing storage localState before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨rfl, rfl⟩
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨⟨⟨reply, nextStorage⟩, nextLocal⟩, middle⟩, queried, continued⟩ := supported
    have head := frames query storage localState before (((reply, nextStorage), nextLocal), middle) queried
    have tailFrame := ih reply nextStorage nextLocal middle result continued
    exact ⟨tailFrame.1.trans head.1, tailFrame.2.trans head.2⟩

/-- The actual owner send commits its returned kernel and keeps native owners/provider even if its reply is None. -/
theorem record_owner_send_frame (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : U64) (plaintext : Pqxdh.Bytes) (storage : Component.Records.RecordOwner Metadata)
    (past : Frames) (before : State n source P KemSK)
    (result : ((Option RawCtxSourceSend.Encrypted × Component.Records.RecordOwner Metadata) × Frames) × State n source P KemSK)
    (supported : result ∈ support
      ((((RawCtxChainOwner.sendOwner (Component.Records.ownerCalls reserve) sender plaintext).run storage).run past).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  change result ∈ support
    (((RawCtxChainOwner.sendOwner (Component.Records.ownerCalls reserve) sender plaintext storage).run past).run before) at supported
  cases empty : plaintext.isEmpty with
  | true =>
    simp only [RawCtxChainOwner.sendOwner, empty, ite_true, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨rfl, rfl⟩
  | false =>
    simp only [RawCtxChainOwner.sendOwner, empty, Bool.false_eq_true, ite_false,
      Component.Records.ownerCalls, StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at supported
    obtain ⟨actual, queried, continued⟩ := supported
    simp only [support_pure, Set.mem_singleton_iff] at continued
    subst result
    exact record_send_owner_provider_frame RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder reserve
      storage.kernel ⟨plaintext, storage.expectedSender, sender, storage.associatedData⟩ past before actual queried


/-- Original empty/decode/validity/refusal receive branches retain the native coordinates of their actual lower result. -/
theorem record_owner_receive_frame (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes) (storage : Component.Records.RecordOwner Metadata)
    (past : Frames) (before : State n source P KemSK)
    (result : ((core.option.Option RawCtxWholeOwner.Decrypted × Component.Records.RecordOwner Metadata) × Frames) × State n source P KemSK)
    (supported : result ∈ support
      ((((RawCtxChainOwner.rawReceive (Component.Records.ownerCalls reserve) decode raw).run storage).run past).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  change result ∈ support
    (((RawCtxChainOwner.rawReceive (Component.Records.ownerCalls reserve) decode raw storage).run past).run before) at supported
  cases empty : raw.isEmpty with
  | true =>
    simp only [RawCtxChainOwner.rawReceive, empty, ite_true, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨rfl, rfl⟩
  | false =>
    cases decoded : decode raw with
    | none =>
      simp only [RawCtxChainOwner.rawReceive, empty, Bool.false_eq_true, ite_false, decoded,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact ⟨rfl, rfl⟩
    | some frame =>
      by_cases valid : RawCtxReceive.ValidFrame storage.expectedSender storage.associatedData frame
      · simp only [RawCtxChainOwner.rawReceive, empty, Bool.false_eq_true, ite_false, decoded, valid, ite_true,
          Component.Records.ownerCalls, StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at supported
        obtain ⟨actual, queried, continued⟩ := supported
        simp only [support_pure, Set.mem_singleton_iff] at continued
        subst result
        exact record_receive_owner_provider_frame storage.kernel frame.sequence
          ⟨raw, frame, storage.associatedData⟩ past before actual queried
      · simp only [RawCtxChainOwner.rawReceive, empty, Bool.false_eq_true, ite_false, decoded, valid,
          StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact ⟨rfl, rfl⟩

/-- The actual original owner handler supplies both native-coordinate frames for every storage/query. -/
theorem record_owner_handler_frame (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : U64) (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (storage : Component.Records.RecordOwner Metadata) (past : Frames) (before : State n source P KemSK)
    (result : ((RawCtxMixedOwner.SourceSpec.Range query × Component.Records.RecordOwner Metadata) × Frames) × State n source P KemSK)
    (supported : result ∈ support
      ((((Component.Records.ownerHandler reserve sender decode query).run storage).run past).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  cases query with
  | inl plaintext => exact record_owner_send_frame reserve sender plaintext storage past before result supported
  | inr raw => exact record_owner_receive_frame reserve decode raw storage past before result supported


/-- Original physical Beacon storage/counters advance while the same native private owners/provider are retained. -/
theorem record_beacon_storage_frame (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (storage : Component.Records.RecordBeacon) (past : Frames) (before : State n source P KemSK)
    (result : ((RawCtxMixedOwner.SourceSpec.Range query × Component.Records.RecordBeacon) × Frames) × State n source P KemSK)
    (supported : result ∈ support
      ((((Component.Records.beaconRecords reserve decode query).run storage).run past).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  change result ∈ support (((RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler
    (Component.Records.ownerHandler reserve) decode query storage).run past).run before) at supported
  cases phase : storage.1 with
  | inactive lifecycle =>
    cases query with
    | inl plaintext =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler, phase,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact ⟨rfl, rfl⟩
    | inr raw =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler, phase,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact ⟨rfl, rfl⟩
  | established shell kernel =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler, phase,
      StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at supported
    obtain ⟨actual, queried, continued⟩ := supported
    simp only [support_pure, Set.mem_singleton_iff] at continued
    subst result
    exact record_owner_handler_frame reserve shell.identityKeyId decode query _ past before actual queried

/-- Original stored Server peer routing retains native owners/provider for all missing routes/peers and actual returned storage. -/
theorem record_server_storage_frame {PeerMetadata : Type}
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (storage : Component.Records.RecordServer Metadata PeerMetadata)
    (past : Frames) (before : State n source P KemSK)
    (result : ((RawCtxServerMixed.SourceSpec.Range query × Component.Records.RecordServer Metadata PeerMetadata) × Frames) × State n source P KemSK)
    (supported : result ∈ support
      ((((Component.Records.serverRecords reserve associatedData sender route decode query).run storage).run past).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  change result ∈ support (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
    (Component.Records.ownerHandler reserve) associatedData sender route decode query storage).run past).run before) at supported
  cases query with
  | inl input =>
    rcases input with ⟨plaintext, keyId⟩
    cases found : storage.server.peers keyId with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, found,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact ⟨rfl, rfl⟩
    | some peer =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, found,
        StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at supported
      obtain ⟨actual, queried, continued⟩ := supported
      simp only [support_pure, Set.mem_singleton_iff] at continued
      subst result
      exact record_owner_handler_frame reserve (sender storage.server.metadata) (fun _ => none)
        (.inl plaintext) _ past before actual queried
  | inr raw =>
    cases routed : route raw with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact ⟨rfl, rfl⟩
    | some keyId =>
      cases found : storage.server.peers keyId with
      | none =>
        simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed, found,
          StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact ⟨rfl, rfl⟩
      | some peer =>
        simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed, found,
          StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at supported
        obtain ⟨actual, queried, continued⟩ := supported
        simp only [support_pure, Set.mem_singleton_iff] at continued
        subst result
        exact record_owner_handler_frame reserve 0#u64 decode (.inr raw) _ past before actual queried


/-- Server publication uses the actual reached state and changes its physical record storage only. -/
theorem record_server_step_frame (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n source P KemSK)
    (result : RawCtxServerMixed.SourceSpec.Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.serverRecordStep reserve route decode query).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  change result ∈ support (Component.Records.serverRecordStep reserve route decode query before) at supported
  cases found : before.1.1.server.world.world.server with
  | none =>
    cases query with
    | inl input =>
      simp only [Component.Records.serverRecordStep, found, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact ⟨rfl, rfl⟩
    | inr raw =>
      simp only [Component.Records.serverRecordStep, found, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact ⟨rfl, rfl⟩
  | some server =>
    simp only [Component.Records.serverRecordStep, found, support_map] at supported
    obtain ⟨actual, actualSupported, rfl⟩ := supported
    exact record_server_storage_frame reserve PqxdhRefinement.absBytes (fun _ => server.sender)
      route decode query server.records [] before actual actualSupported

/-- Beacon publication commits returned physical phase/counter/Frames into the same actual reached state. -/
theorem record_beacon_step_frame (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : State n source P KemSK) (result : RawCtxMixedOwner.SourceSpec.Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.beaconRecordStep reserve decode owner query).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  change result ∈ support (Component.Records.beaconRecordStep reserve decode owner query before) at supported
  cases found : before.1.1.server.world.world.owners[owner]? with
  | none =>
    simp only [Component.Records.beaconRecordStep, found, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨rfl, rfl⟩
  | some phase =>
    simp only [Component.Records.beaconRecordStep, found, support_map] at supported
    obtain ⟨actual, actualSupported, rfl⟩ := supported
    exact record_beacon_storage_frame reserve decode query
      (phase, before.1.1.server.world.world.ownerRaw owner) [] before actual actualSupported

/-- All four original physical record cases retain native private owners/provider with their actual lower publication. -/
theorem record_world_query_owner_provider_frame (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : (PqxdhRecordLiftInterface.RecordSpec .O).Domain) (before : State n source P KemSK)
    (result : (PqxdhRecordLiftInterface.RecordSpec .O).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.recordWorldQuery reserve route decode query).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  rcases query with ((input | raw) | ⟨owner, (plaintext | raw)⟩)
  · exact record_server_step_frame reserve route decode (.inl input) before result supported
  · exact record_server_step_frame reserve route decode (.inr raw) before result supported
  · exact record_beacon_step_frame reserve decode owner (.inl plaintext) before result supported
  · exact record_beacon_step_frame reserve decode owner (.inr raw) before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_storage_owner_provider_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_storage_owner_provider_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_send_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_send_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_receive_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_receive_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_handler_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_handler_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_beacon_storage_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_beacon_storage_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_server_storage_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_server_storage_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_server_step_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_server_step_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_beacon_step_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_beacon_step_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_query_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_query_owner_provider_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_send_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_receive_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_receive_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_handler_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_send_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_receive_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_beacon_storage_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_handler_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_server_storage_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_handler_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_server_step_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_server_storage_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_beacon_step_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_beacon_storage_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_query_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_server_step_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_beacon_step_frame]
