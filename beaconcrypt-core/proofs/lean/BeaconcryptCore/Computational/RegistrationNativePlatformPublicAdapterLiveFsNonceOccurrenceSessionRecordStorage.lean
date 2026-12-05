-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceSessionRecords

/-! Actual physical record storage and publication retain the internal session/provider condition on the same full callback results, with real storage, Frames and optional branches intact. -/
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

/-- The actual owner send commits its returned kernel and keeps session invariant even if its reply is None. -/
theorem record_owner_send_atom_session_invariant (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : U64) (plaintext : Pqxdh.Bytes) (storage : Component.Records.RecordOwner Metadata)
    (past : Frames) (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : ((Option RawCtxSourceSend.Encrypted × Component.Records.RecordOwner Metadata) × Frames) × State n source P KemSK)
    (supported : result ∈ support
      ((((RawCtxChainOwner.sendOwner (Component.Records.ownerCalls reserve) sender plaintext).run storage).run past).run before)) :
    AtomSessionInvariant result.2 := by
  change result ∈ support
    (((RawCtxChainOwner.sendOwner (Component.Records.ownerCalls reserve) sender plaintext storage).run past).run before) at supported
  cases empty : plaintext.isEmpty with
  | true =>
    simp only [RawCtxChainOwner.sendOwner, empty, ite_true, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | false =>
    simp only [RawCtxChainOwner.sendOwner, empty, Bool.false_eq_true, ite_false,
      Component.Records.ownerCalls, StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at supported
    obtain ⟨actual, queried, continued⟩ := supported
    simp only [support_pure, Set.mem_singleton_iff] at continued
    subst result
    exact record_send_atom_session_invariant RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder reserve
      storage.kernel ⟨plaintext, storage.expectedSender, sender, storage.associatedData⟩ past before held actual queried


/-- Original empty/decode/validity/refusal receive branches retain session invariant on their actual lower result. -/
theorem record_owner_receive_atom_session_invariant (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes) (storage : Component.Records.RecordOwner Metadata)
    (past : Frames) (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : ((core.option.Option RawCtxWholeOwner.Decrypted × Component.Records.RecordOwner Metadata) × Frames) × State n source P KemSK)
    (supported : result ∈ support
      ((((RawCtxChainOwner.rawReceive (Component.Records.ownerCalls reserve) decode raw).run storage).run past).run before)) :
    AtomSessionInvariant result.2 := by
  change result ∈ support
    (((RawCtxChainOwner.rawReceive (Component.Records.ownerCalls reserve) decode raw storage).run past).run before) at supported
  cases empty : raw.isEmpty with
  | true =>
    simp only [RawCtxChainOwner.rawReceive, empty, ite_true, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | false =>
    cases decoded : decode raw with
    | none =>
      simp only [RawCtxChainOwner.rawReceive, empty, Bool.false_eq_true, ite_false, decoded,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact held
    | some frame =>
      by_cases valid : RawCtxReceive.ValidFrame storage.expectedSender storage.associatedData frame
      · simp only [RawCtxChainOwner.rawReceive, empty, Bool.false_eq_true, ite_false, decoded, valid, ite_true,
          Component.Records.ownerCalls, StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at supported
        obtain ⟨actual, queried, continued⟩ := supported
        simp only [support_pure, Set.mem_singleton_iff] at continued
        subst result
        exact record_receive_atom_session_invariant storage.kernel frame.sequence
          ⟨raw, frame, storage.associatedData⟩ past before held actual queried
      · simp only [RawCtxChainOwner.rawReceive, empty, Bool.false_eq_true, ite_false, decoded, valid,
          StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact held

/-- The actual original owner handler supplies session-invariant preservation for every storage/query. -/
theorem record_owner_handler_atom_session_invariant (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : U64) (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (storage : Component.Records.RecordOwner Metadata) (past : Frames) (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : ((RawCtxMixedOwner.SourceSpec.Range query × Component.Records.RecordOwner Metadata) × Frames) × State n source P KemSK)
    (supported : result ∈ support
      ((((Component.Records.ownerHandler reserve sender decode query).run storage).run past).run before)) :
    AtomSessionInvariant result.2 := by
  cases query with
  | inl plaintext => exact record_owner_send_atom_session_invariant reserve sender plaintext storage past before held result supported
  | inr raw => exact record_owner_receive_atom_session_invariant reserve decode raw storage past before held result supported


/-- Original physical Beacon storage/counters advance while the same session invariant is retained. -/
theorem record_beacon_storage_atom_session_invariant (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (storage : Component.Records.RecordBeacon) (past : Frames) (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : ((RawCtxMixedOwner.SourceSpec.Range query × Component.Records.RecordBeacon) × Frames) × State n source P KemSK)
    (supported : result ∈ support
      ((((Component.Records.beaconRecords reserve decode query).run storage).run past).run before)) :
    AtomSessionInvariant result.2 := by
  change result ∈ support (((RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler
    (Component.Records.ownerHandler reserve) decode query storage).run past).run before) at supported
  cases phase : storage.1 with
  | inactive lifecycle =>
    cases query with
    | inl plaintext =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler, phase,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact held
    | inr raw =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler, phase,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact held
  | established shell kernel =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler, phase,
      StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at supported
    obtain ⟨actual, queried, continued⟩ := supported
    simp only [support_pure, Set.mem_singleton_iff] at continued
    subst result
    exact record_owner_handler_atom_session_invariant reserve shell.identityKeyId decode query _ past before held actual queried

/-- Original stored Server peer routing retains session invariant for all missing routes/peers and actual returned storage. -/
theorem record_server_storage_atom_session_invariant {PeerMetadata : Type}
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (storage : Component.Records.RecordServer Metadata PeerMetadata)
    (past : Frames) (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : ((RawCtxServerMixed.SourceSpec.Range query × Component.Records.RecordServer Metadata PeerMetadata) × Frames) × State n source P KemSK)
    (supported : result ∈ support
      ((((Component.Records.serverRecords reserve associatedData sender route decode query).run storage).run past).run before)) :
    AtomSessionInvariant result.2 := by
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
      exact held
    | some peer =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, found,
        StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at supported
      obtain ⟨actual, queried, continued⟩ := supported
      simp only [support_pure, Set.mem_singleton_iff] at continued
      subst result
      exact record_owner_handler_atom_session_invariant reserve (sender storage.server.metadata) (fun _ => none)
        (.inl plaintext) _ past before held actual queried
  | inr raw =>
    cases routed : route raw with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact held
    | some keyId =>
      cases found : storage.server.peers keyId with
      | none =>
        simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed, found,
          StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact held
      | some peer =>
        simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed, found,
          StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at supported
        obtain ⟨actual, queried, continued⟩ := supported
        simp only [support_pure, Set.mem_singleton_iff] at continued
        subst result
        exact record_owner_handler_atom_session_invariant reserve 0#u64 decode (.inr raw) _ past before held actual queried


/-- Server publication uses the actual reached state and changes its physical record storage only. -/
theorem record_server_step_atom_session_invariant (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : RawCtxServerMixed.SourceSpec.Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.serverRecordStep reserve route decode query).run before)) :
    AtomSessionInvariant result.2 := by
  change result ∈ support (Component.Records.serverRecordStep reserve route decode query before) at supported
  cases found : before.1.1.server.world.world.server with
  | none =>
    cases query with
    | inl input =>
      simp only [Component.Records.serverRecordStep, found, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact held
    | inr raw =>
      simp only [Component.Records.serverRecordStep, found, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact held
  | some server =>
    simp only [Component.Records.serverRecordStep, found, support_map] at supported
    obtain ⟨actual, actualSupported, rfl⟩ := supported
    exact record_server_storage_atom_session_invariant reserve PqxdhRefinement.absBytes (fun _ => server.sender)
      route decode query server.records [] before held actual actualSupported

/-- Beacon publication commits returned physical phase/counter/Frames into the same actual reached state. -/
theorem record_beacon_step_atom_session_invariant (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : State n source P KemSK) (held : AtomSessionInvariant before) (result : RawCtxMixedOwner.SourceSpec.Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.beaconRecordStep reserve decode owner query).run before)) :
    AtomSessionInvariant result.2 := by
  change result ∈ support (Component.Records.beaconRecordStep reserve decode owner query before) at supported
  cases found : before.1.1.server.world.world.owners[owner]? with
  | none =>
    simp only [Component.Records.beaconRecordStep, found, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | some phase =>
    simp only [Component.Records.beaconRecordStep, found, support_map] at supported
    obtain ⟨actual, actualSupported, rfl⟩ := supported
    exact record_beacon_storage_atom_session_invariant reserve decode query
      (phase, before.1.1.server.world.world.ownerRaw owner) [] before held actual actualSupported

/-- All four original physical record cases retain session invariant with their actual lower publication. -/
theorem record_world_atom_session_invariant (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : (PqxdhRecordLiftInterface.RecordSpec .O).Domain) (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : (PqxdhRecordLiftInterface.RecordSpec .O).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.recordWorldQuery reserve route decode query).run before)) :
    AtomSessionInvariant result.2 := by
  rcases query with ((input | raw) | ⟨owner, (plaintext | raw)⟩)
  · exact record_server_step_atom_session_invariant reserve route decode (.inl input) before held result supported
  · exact record_server_step_atom_session_invariant reserve route decode (.inr raw) before held result supported
  · exact record_beacon_step_atom_session_invariant reserve decode owner (.inl plaintext) before held result supported
  · exact record_beacon_step_atom_session_invariant reserve decode owner (.inr raw) before held result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_send_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_send_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_receive_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_receive_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_handler_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_handler_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_beacon_storage_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_beacon_storage_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_server_storage_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_server_storage_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_server_step_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_server_step_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_beacon_step_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_beacon_step_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_atom_session_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_send_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_receive_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_receive_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_handler_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_send_atom_session_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_receive_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_beacon_storage_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_handler_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_server_storage_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_owner_handler_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_server_step_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_server_storage_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_beacon_step_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_beacon_storage_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_server_step_atom_session_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_beacon_step_atom_session_invariant]
