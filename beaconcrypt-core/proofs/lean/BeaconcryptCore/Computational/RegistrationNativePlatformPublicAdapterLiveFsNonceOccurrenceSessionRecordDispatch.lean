-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceSessionRecordStorage

/-! Actual guarded public record dispatch preserves the internal session/provider condition on the same complete reached state, including real masks, physical owner routing, refusals and all four typed record cases. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A E I : Type} {base : OracleSpec I}

/-- The actual final Native mask preserves the local session condition supplied by the same full body. -/
theorem finish_native_atom_session_invariant (work : ServiceM n source P KemSK A)
    (before : State n source P KemSK)
    (steps : ∀ actual, actual ∈ support (work.run before) → AtomSessionInvariant actual.2)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((Component.finishNative work).run before)) : AtomSessionInvariant result.2 := by
  change result ∈ support ((fun actual =>
    (actual.1, ((maskNative actual.2.1.1, actual.2.1.2), actual.2.2))) <$> work.run before) at supported
  simp only [support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact steps actual actualSupported

/-- Literal public refusal either returns unchanged or runs the same physical record callback. -/
theorem record_guard_atom_session_invariant
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : (PqxdhRecordLiftInterface.RecordSpec .O).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.guardedRecordWord reserve route decode query).run before)) :
    AtomSessionInvariant result.2 := by
  change result ∈ support (Component.Records.guardedRecordWord reserve route decode query before) at supported
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query))
    (Component.Records.recordShell before.1.1.server.world.world) with
  | some reply =>
    simp only [Component.Records.guardedRecordWord, refused, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | none =>
    simp only [Component.Records.guardedRecordWord, refused] at supported
    exact record_world_atom_session_invariant reserve route decode query before held result supported

/-- Public owner routing and its actual Get/final masks retain the complete reached session invariant. -/
theorem record_queries_atom_session_invariant
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : (PqxdhRecordLiftInterface.RecordSpec .O).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.recordQueries reserve route decode query).run before)) :
    AtomSessionInvariant result.2 := by
  rcases query with ((input | raw) | ⟨owner, (plaintext | raw)⟩)
  · exact finish_native_atom_session_invariant _ before
      (record_guard_atom_session_invariant reserve route decode (.inl (.inl input)) before held) result supported
  · exact finish_native_atom_session_invariant _ before
      (record_guard_atom_session_invariant reserve route decode (.inl (.inr raw)) before held) result supported
  · simp only [Component.Records.recordQueries, StateT.run_bind, get_native_run, pure_bind] at supported
    cases found : before.1.1.beacons[owner]? with
    | none =>
      simp only [maskNative, found] at supported
      subst result
      exact held
    | some selected =>
      simp only [maskNative, found] at supported
      exact finish_native_atom_session_invariant _ ((maskNative before.1.1, before.1.2), before.2)
        (record_guard_atom_session_invariant reserve route decode (.inr (selected.worldOwner, .inl plaintext)) _ (held))
        result supported
  · simp only [Component.Records.recordQueries, StateT.run_bind, get_native_run, pure_bind] at supported
    cases found : before.1.1.beacons[owner]? with
    | none =>
      simp only [maskNative, found] at supported
      subst result
      exact held
    | some selected =>
      simp only [maskNative, found] at supported
      exact finish_native_atom_session_invariant _ ((maskNative before.1.1, before.1.2), before.2)
        (record_guard_atom_session_invariant reserve route decode (.inr (selected.worldOwner, .inr raw)) _ (held))
        result supported

variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (exposed : Bool)

/-- The actual typed server send keeps entering observations and the same complete reached session invariant. -/
theorem typed_server_send_atom_session_invariant (keyId : U64) (plaintext : Pqxdh.Bytes)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.serverSend keyId plaintext)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.serverSend keyId plaintext))).run before)) :
    AtomSessionInvariant result.2.2 := by
  change result ∈ support ((Component.Commands.liftObserved
    (Component.Records.recordQueries cfg.reserveFrame cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inl (.inl (plaintext, keyId))))).run before) at supported
  simp only [Component.Commands.liftObserved, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact record_queries_atom_session_invariant cfg.reserveFrame cfg.route
    (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inl (.inl (plaintext, keyId))) before.2 held actual actualSupported

/-- The actual typed server raw keeps entering observations and the same complete reached session invariant. -/
theorem typed_server_raw_atom_session_invariant (raw : Pqxdh.Bytes)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.serverRaw raw)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.serverRaw raw))).run before)) :
    AtomSessionInvariant result.2.2 := by
  change result ∈ support ((Component.Commands.liftObserved
    (Component.Records.recordQueries cfg.reserveFrame cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inl (.inr raw)))).run before) at supported
  simp only [Component.Commands.liftObserved, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact record_queries_atom_session_invariant cfg.reserveFrame cfg.route
    (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inl (.inr raw)) before.2 held actual actualSupported

/-- The actual typed beacon send keeps entering observations and the same complete reached session invariant. -/
theorem typed_beacon_send_atom_session_invariant (owner : Nat) (plaintext : Pqxdh.Bytes)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.beaconSend owner plaintext)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.beaconSend owner plaintext))).run before)) :
    AtomSessionInvariant result.2.2 := by
  change result ∈ support ((Component.Commands.liftObserved
    (Component.Records.recordQueries cfg.reserveFrame cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inr (owner, .inl plaintext)))).run before) at supported
  simp only [Component.Commands.liftObserved, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact record_queries_atom_session_invariant cfg.reserveFrame cfg.route
    (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inr (owner, .inl plaintext)) before.2 held actual actualSupported

/-- The actual typed beacon raw keeps entering observations and the same complete reached session invariant. -/
theorem typed_beacon_raw_atom_session_invariant (owner : Nat) (raw : Pqxdh.Bytes)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.beaconRaw owner raw)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.beaconRaw owner raw))).run before)) :
    AtomSessionInvariant result.2.2 := by
  change result ∈ support ((Component.Commands.liftObserved
    (Component.Records.recordQueries cfg.reserveFrame cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inr (owner, .inr raw)))).run before) at supported
  simp only [Component.Commands.liftObserved, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact record_queries_atom_session_invariant cfg.reserveFrame cfg.route
    (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inr (owner, .inr raw)) before.2 held actual actualSupported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_native_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_native_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_guard_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_guard_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_queries_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_queries_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_server_send_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_server_send_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_server_raw_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_server_raw_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_beacon_send_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_beacon_send_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_beacon_raw_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_beacon_raw_atom_session_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_native_atom_session_invariant includes [support_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_guard_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_queries_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_native_atom_session_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_guard_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_server_send_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_queries_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_server_raw_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_queries_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_beacon_send_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_queries_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_beacon_raw_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_queries_atom_session_invariant]
