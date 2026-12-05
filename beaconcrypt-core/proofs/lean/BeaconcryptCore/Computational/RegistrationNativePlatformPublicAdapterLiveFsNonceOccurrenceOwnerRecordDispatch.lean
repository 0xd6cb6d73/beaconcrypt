-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceOwnerRecordStorage

/-! Actual record guards and public owner routing retain native private coordinates on the same reached state. -/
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

/-- The actual post-callback mask retains the same returned native owners and provider. -/
theorem finish_native_owner_provider_frame (work : ServiceM n source P KemSK A)
    (before : State n source P KemSK)
    (frames : ∀ actual, actual ∈ support (work.run before) →
      actual.2.1.1.beacons = before.1.1.beacons ∧ actual.2.1.2.1 = before.1.2.1)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((Component.finishNative work).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  change result ∈ support ((fun actual =>
    (actual.1, ((maskNative actual.2.1.1, actual.2.1.2), actual.2.2))) <$> work.run before) at supported
  simp only [support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact frames actual actualSupported

/-- Literal public refusal either returns unchanged or runs the same physical record callback. -/
theorem record_guard_owner_provider_frame
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK)
    (result : (PqxdhRecordLiftInterface.RecordSpec .O).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.guardedRecordWord reserve route decode query).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  change result ∈ support (Component.Records.guardedRecordWord reserve route decode query before) at supported
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query))
    (Component.Records.recordShell before.1.1.server.world.world) with
  | some reply =>
    simp only [Component.Records.guardedRecordWord, refused, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨rfl, rfl⟩
  | none =>
    simp only [Component.Records.guardedRecordWord, refused] at supported
    exact record_world_query_owner_provider_frame reserve route decode query before result supported

/-- Public owner routing and its actual Get/final masks retain the complete reached native private coordinates. -/
theorem record_queries_owner_provider_frame
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK)
    (result : (PqxdhRecordLiftInterface.RecordSpec .O).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.recordQueries reserve route decode query).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  rcases query with ((input | raw) | ⟨owner, (plaintext | raw)⟩)
  · exact finish_native_owner_provider_frame _ before
      (record_guard_owner_provider_frame reserve route decode (.inl (.inl input)) before) result supported
  · exact finish_native_owner_provider_frame _ before
      (record_guard_owner_provider_frame reserve route decode (.inl (.inr raw)) before) result supported
  · simp only [Component.Records.recordQueries, StateT.run_bind, get_native_run, pure_bind] at supported
    cases found : before.1.1.beacons[owner]? with
    | none =>
      simp only [maskNative, found] at supported
      subst result
      exact ⟨rfl, rfl⟩
    | some selected =>
      simp only [maskNative, found] at supported
      exact finish_native_owner_provider_frame _ ((maskNative before.1.1, before.1.2), before.2)
        (record_guard_owner_provider_frame reserve route decode (.inr (selected.worldOwner, .inl plaintext)) _)
        result supported
  · simp only [Component.Records.recordQueries, StateT.run_bind, get_native_run, pure_bind] at supported
    cases found : before.1.1.beacons[owner]? with
    | none =>
      simp only [maskNative, found] at supported
      subst result
      exact ⟨rfl, rfl⟩
    | some selected =>
      simp only [maskNative, found] at supported
      exact finish_native_owner_provider_frame _ ((maskNative before.1.1, before.1.2), before.2)
        (record_guard_owner_provider_frame reserve route decode (.inr (selected.worldOwner, .inr raw)) _)
        result supported

variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (exposed : Bool)

/-- The actual typed server send keeps entering observations and the same complete reached native private coordinates. -/
theorem typed_server_send_owner_provider_frame (keyId : U64) (plaintext : Pqxdh.Bytes)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.serverSend keyId plaintext)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.serverSend keyId plaintext))).run before)) :
    result.2.2.1.1.beacons = before.2.1.1.beacons ∧ result.2.2.1.2.1 = before.2.1.2.1 := by
  change result ∈ support ((Component.Commands.liftObserved
    (Component.Records.recordQueries cfg.reserveFrame cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inl (.inl (plaintext, keyId))))).run before) at supported
  simp only [Component.Commands.liftObserved, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact record_queries_owner_provider_frame cfg.reserveFrame cfg.route
    (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inl (.inl (plaintext, keyId))) before.2 actual actualSupported

/-- The actual typed server raw keeps entering observations and the same complete reached native private coordinates. -/
theorem typed_server_raw_owner_provider_frame (raw : Pqxdh.Bytes)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.serverRaw raw)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.serverRaw raw))).run before)) :
    result.2.2.1.1.beacons = before.2.1.1.beacons ∧ result.2.2.1.2.1 = before.2.1.2.1 := by
  change result ∈ support ((Component.Commands.liftObserved
    (Component.Records.recordQueries cfg.reserveFrame cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inl (.inr raw)))).run before) at supported
  simp only [Component.Commands.liftObserved, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact record_queries_owner_provider_frame cfg.reserveFrame cfg.route
    (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inl (.inr raw)) before.2 actual actualSupported

/-- The actual typed beacon send keeps entering observations and the same complete reached native private coordinates. -/
theorem typed_beacon_send_owner_provider_frame (owner : Nat) (plaintext : Pqxdh.Bytes)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.beaconSend owner plaintext)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.beaconSend owner plaintext))).run before)) :
    result.2.2.1.1.beacons = before.2.1.1.beacons ∧ result.2.2.1.2.1 = before.2.1.2.1 := by
  change result ∈ support ((Component.Commands.liftObserved
    (Component.Records.recordQueries cfg.reserveFrame cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inr (owner, .inl plaintext)))).run before) at supported
  simp only [Component.Commands.liftObserved, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact record_queries_owner_provider_frame cfg.reserveFrame cfg.route
    (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inr (owner, .inl plaintext)) before.2 actual actualSupported

/-- The actual typed beacon raw keeps entering observations and the same complete reached native private coordinates. -/
theorem typed_beacon_raw_owner_provider_frame (owner : Nat) (raw : Pqxdh.Bytes)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.beaconRaw owner raw)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.beaconRaw owner raw))).run before)) :
    result.2.2.1.1.beacons = before.2.1.1.beacons ∧ result.2.2.1.2.1 = before.2.1.2.1 := by
  change result ∈ support ((Component.Commands.liftObserved
    (Component.Records.recordQueries cfg.reserveFrame cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inr (owner, .inr raw)))).run before) at supported
  simp only [Component.Commands.liftObserved, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact record_queries_owner_provider_frame cfg.reserveFrame cfg.route
    (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inr (owner, .inr raw)) before.2 actual actualSupported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_native_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_native_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_guard_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_guard_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_queries_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_queries_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_server_send_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_server_send_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_server_raw_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_server_raw_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_beacon_send_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_beacon_send_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_beacon_raw_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_beacon_raw_owner_provider_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_guard_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_query_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_queries_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_native_owner_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_guard_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_server_send_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_queries_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_server_raw_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_queries_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_beacon_send_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_queries_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_beacon_raw_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_queries_owner_provider_frame]
