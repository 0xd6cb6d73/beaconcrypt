-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsRecordRouting

/-! Physical publication and the actual CBOR guard retain full returned Word state, current masks and public-to-physical Beacon owner lookup. Resource bounds include every refusal. The original frame gate supplies the submitted-plaintext cap internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open Component.Records
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

private theorem record_bind_apply {X Y S : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = work before >>= fun result => next result.1 result.2 := rfl

private theorem record_pure_apply {X S : Type} {m : Type → Type} [Monad m] (value : X) (before : S) :
    (pure value : StateT S m X) before = pure (value, before) := rfl

/-- Exact per-request upper allowance for original record sends and raw receives. -/
def recordCost (kind : QueryClass) : PqxdhRecordLiftInterface.RecordQuery → Nat
  | .inl (.inl _) | .inr (_, .inl _) => match kind with | .raw => 0 | _ => 1
  | .inl (.inr _) | .inr (_, .inr _) => openingCost kind

/-- Physical Server publication maps the complete returned storage/frames over its actual reached Word, without further queries. -/
theorem record_server_step_class (kind : QueryClass)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n source P KemSK) :
    ((serverRecordStep reserve route decode query).run before).IsQueryBoundP (servicePredicate kind)
      (recordCost kind (.inl query)) := by
  simp only [serverRecordStep, StateT.run]
  cases before.1.1.server.world.world.server with
  | none => cases query <;> exact isQueryBoundP_pure (servicePredicate kind) _ _
  | some server =>
    simp only [isQueryBoundP_map_iff]
    cases query with
    | inl input =>
      simp only [recordCost]
      convert record_server_class kind reserve PqxdhRefinement.absBytes (fun _ => server.sender) route decode (.inl input) server.records [] before using 1 <;> rfl
    | inr raw => simpa only [recordCost, Sum.isRight_inr, ite_true, StateT.run] using
        record_server_class kind reserve PqxdhRefinement.absBytes (fun _ => server.sender) route decode (.inr raw) server.records [] before

/-- Physical Beacon publication keeps all phase/attempt/frame changes and the same reached Word; missing owners are pure. -/
theorem record_beacon_step_class (kind : QueryClass)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (decode : RawCtxReceive.FrameDecoder)
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) (before : State n source P KemSK) :
    ((beaconRecordStep reserve decode owner query).run before).IsQueryBoundP (servicePredicate kind)
      (recordCost kind (.inr (owner, query))) := by
  simp only [beaconRecordStep, StateT.run]
  cases before.1.1.server.world.world.owners[owner]? with
  | none => exact isQueryBoundP_pure (servicePredicate kind) _ _
  | some phase =>
    simp only [isQueryBoundP_map_iff]
    cases query with
    | inl plain =>
      simp only [recordCost]
      convert record_beacon_class kind reserve decode (.inl plain) (phase, before.1.1.server.world.world.ownerRaw owner) [] before using 1 <;> rfl
    | inr raw => simpa only [recordCost, Sum.isRight_inr, ite_true, StateT.run] using
        record_beacon_class kind reserve decode (.inr raw) (phase, before.1.1.server.world.world.ownerRaw owner) [] before

/-- Literal physical record dispatch supplies both role bounds internally. -/
theorem record_world_class (kind : QueryClass)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) :
    ((recordWorldQuery reserve route decode query).run before).IsQueryBoundP (servicePredicate kind) (recordCost kind query) := by
  rcases query with (send | raw) | ⟨owner, send | raw⟩
  · exact record_server_step_class kind reserve route decode (.inl send) before
  · exact record_server_step_class kind reserve route decode (.inr raw) before
  · exact record_beacon_step_class kind reserve decode owner (.inl send) before
  · exact record_beacon_step_class kind reserve decode owner (.inr raw) before

/-- The actual frame-size refusal runs before callbacks and adds no resource. -/
theorem record_guarded_class (kind : QueryClass)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) :
    ((guardedRecordWord reserve route decode query).run before).IsQueryBoundP (servicePredicate kind) (recordCost kind query) := by
  simp only [guardedRecordWord, StateT.run]
  cases CborRecordWorldClient.refusal (n := n) (.inr (.inr query)) (recordShell before.1.1.server.world.world) with
  | none => exact record_world_class kind reserve route decode query before
  | some reply => exact isQueryBoundP_pure (servicePredicate kind) _ _

/-- Public Beacon handles select their actual physical owner internally; both native masks retain the same resource bound. -/
theorem record_queries_class (kind : QueryClass)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) :
    ((recordQueries reserve route decode query).run before).IsQueryBoundP (servicePredicate kind) (recordCost kind query) := by
  rcases query with operation | ⟨owner, send | raw⟩
  · exact finish_native_class_bound kind _ _ before (record_guarded_class kind reserve route decode (.inl operation) before)
  · simp only [recordQueries, StateT.run, record_bind_apply, getNative, nativeWork, map_pure, pure_bind]
    cases (maskNative before.1.1).beacons[owner]? with
    | none => exact isQueryBoundP_pure (servicePredicate kind) _ _
    | some selected => exact finish_native_class_bound kind _ _ _ (record_guarded_class kind reserve route decode _ _)
  · simp only [recordQueries, StateT.run, record_bind_apply, getNative, nativeWork, map_pure, pure_bind]
    cases (maskNative before.1.1).beacons[owner]? with
    | none => exact isQueryBoundP_pure (servicePredicate kind) _ _
    | some selected => exact finish_native_class_bound kind _ _ _ (record_guarded_class kind reserve route decode _ _)

/-- Original CBOR admission bounds plaintext on either supported Usize width; no width or size promise is added. -/
theorem record_next_fits_size (plaintext sequence sender : Nat)
    (admitted : CborRecordWorldClient.nextFits plaintext sequence sender = true) : plaintext ≤ Usize.max := by
  have frame : CborSizing.frameLen (sequence + 1) sender (plaintext + 80) ≤ CborSizing.maxMessageSize := by
    simpa only [CborRecordWorldClient.nextFits, decide_eq_true_eq] using admitted
  have payload : plaintext ≤ CborSizing.maxMessageSize := by
    simp only [CborSizing.frameLen, CborSizing.byteStringLen] at frame
    omega
  rcases Usize.bounds_eq with width | width <;>
    simp only [width, U32.max_eq, U64.max_eq, CborSizing.maxMessageSize] at * <;> omega

private theorem server_step_fits (maximum : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain)
    (fits : match query with | .inl input => input.1.length ≤ maximum | .inr _ => True)
    (before : State n source P KemSK) :
    ((serverRecordStep reserve route decode query).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ maximum) := by
  simp only [serverRecordStep, StateT.run]
  cases before.1.1.server.world.world.server with
  | none => cases query <;> exact allQueriesSatisfy_pure _ _
  | some server =>
    simp only [AllQueriesSatisfy, isQueryBound_map_iff]
    convert record_server_fits maximum reserve PqxdhRefinement.absBytes (fun _ => server.sender) route decode query fits server.records [] before using 1; rfl

private theorem beacon_step_fits (maximum : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (decode : RawCtxReceive.FrameDecoder)
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (fits : match query with | .inl plaintext => plaintext.length ≤ maximum | .inr _ => True)
    (before : State n source P KemSK) :
    ((beaconRecordStep reserve decode owner query).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ maximum) := by
  simp only [beaconRecordStep, StateT.run]
  cases before.1.1.server.world.world.owners[owner]? with
  | none => exact allQueriesSatisfy_pure _ _
  | some phase =>
    simp only [AllQueriesSatisfy, isQueryBound_map_iff]
    convert record_beacon_fits maximum reserve decode query fits (phase, before.1.1.server.world.world.ownerRaw owner) [] before using 1; rfl

/-- The physical public guard discharges submitted-byte fit internally, including forwarded missing-peer and inactive-owner cases. -/
theorem record_guarded_fits
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) :
    ((guardedRecordWord reserve route decode query).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ Usize.max) := by
  rcases query with (⟨plaintext, kid⟩ | raw) | ⟨owner, plaintext | raw⟩
  · cases found : before.1.1.server.world.world.server with
    | none =>
      simp only [guardedRecordWord, StateT.run, recordShell, CborRecordWorldClient.refusal, found,
        Option.map_none, recordWorldQuery, serverRecordStep]
      exact allQueriesSatisfy_pure _ _
    | some server =>
      cases peer : server.records.server.peers kid with
      | none =>
        simp [guardedRecordWord, StateT.run, recordShell, CborRecordWorldClient.refusal, found, peer,
          recordWorldQuery, serverRecordStep, serverRecords,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send,
          record_pure_apply, map_pure, AllQueriesSatisfy]
        exact allQueriesSatisfy_pure _ _
      | some peerState =>
        simp only [guardedRecordWord, StateT.run, recordShell, CborRecordWorldClient.refusal, found, peer,
          Option.map_some, recordWorldQuery]
        by_cases admitted : CborRecordWorldClient.nextFits plaintext.length peerState.kernel.control.send_sequence.val server.sender.val = true
        · simp only [admitted, ite_true]
          exact server_step_fits Usize.max reserve route decode (.inl (plaintext,kid)) (record_next_fits_size _ _ _ admitted) before
        · simp only [admitted, Bool.false_eq_true, ite_false]
          exact allQueriesSatisfy_pure _ _
  · exact no_seals_plaintext_fits _ Usize.max (by
      simpa only [recordCost, openingCost] using
        (record_guarded_class .seal reserve route decode (.inl (.inr raw)) before))
  · cases found : before.1.1.server.world.world.owners[owner]? with
    | none =>
      simp only [guardedRecordWord, StateT.run, recordShell, CborRecordWorldClient.refusal, found,
        Option.bind_none, recordWorldQuery, beaconRecordStep]
      exact allQueriesSatisfy_pure _ _
    | some phase =>
      cases phase with
      | inactive lifecycle =>
        simp [guardedRecordWord, StateT.run, recordShell, CborRecordWorldClient.refusal, found,
          recordWorldQuery, beaconRecordStep, beaconRecords,
          RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler,
          record_pure_apply, map_pure, AllQueriesSatisfy]
        exact allQueriesSatisfy_pure _ _
      | established shell kernel =>
        simp only [guardedRecordWord, StateT.run, recordShell, CborRecordWorldClient.refusal, found,
          Option.bind_some, recordWorldQuery]
        by_cases admitted : CborRecordWorldClient.nextFits plaintext.length kernel.control.send_sequence.val shell.identityKeyId.val = true
        · simp only [admitted, ite_true]
          exact beacon_step_fits Usize.max reserve decode owner (.inl plaintext) (record_next_fits_size _ _ _ admitted) before
        · simp only [admitted, Bool.false_eq_true, ite_false]
          exact allQueriesSatisfy_pure _ _
  · exact no_seals_plaintext_fits _ Usize.max (by
      simpa only [recordCost, openingCost] using
        (record_guarded_class .seal reserve route decode (.inr (owner, .inr raw)) before))

private theorem record_finish_fits {X : Type} (work : ServiceM n source P KemSK X)
    (maximum : Nat) (before : State n source P KemSK)
    (bounded : (work.run before).AllQueriesSatisfy (fun query => servicePlaintextCost query ≤ maximum)) :
    ((Component.finishNative work).run before).AllQueriesSatisfy (fun query => servicePlaintextCost query ≤ maximum) := by
  simpa only [Component.finishNative, StateT.run, AllQueriesSatisfy, isQueryBound_map_iff] using bounded

/-- Actual public routing, current-only Get/finish masks and physical owner selection preserve the internally supplied plaintext cap. -/
theorem record_queries_fits
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) :
    ((recordQueries reserve route decode query).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ Usize.max) := by
  rcases query with operation | ⟨owner, send | raw⟩
  · simpa only [recordQueries, Component.finishNative, StateT.run, AllQueriesSatisfy, isQueryBound_map_iff] using
      record_guarded_fits reserve route decode (.inl operation) before
  · simp only [recordQueries, StateT.run, record_bind_apply, getNative, nativeWork, map_pure, pure_bind]
    cases (maskNative before.1.1).beacons[owner]? with
    | none => exact allQueriesSatisfy_pure _ _
    | some selected =>
      exact record_finish_fits _ _ _
        (record_guarded_fits reserve route decode (.inr (selected.worldOwner, .inl send))
          ((maskNative before.1.1, before.1.2), before.2))
  · simp only [recordQueries, StateT.run, record_bind_apply, getNative, nativeWork, map_pure, pure_bind]
    cases (maskNative before.1.1).beacons[owner]? with
    | none => exact allQueriesSatisfy_pure _ _
    | some selected =>
      exact record_finish_fits _ _ _
        (record_guarded_fits reserve route decode (.inr (selected.worldOwner, .inr raw))
          ((maskNative before.1.1, before.1.2), before.2))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.recordCost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.recordCost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_server_step_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_server_step_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_beacon_step_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_beacon_step_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_world_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_world_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_guarded_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_guarded_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_queries_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_queries_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_next_fits_size' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_next_fits_size
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_guarded_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_guarded_fits
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_queries_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_queries_fits

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_next_fits_size includes [Aeneas.Std.Usize.bounds_eq]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_queries_class includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_guarded_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_guarded_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_next_fits_size,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_server_fits,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_beacon_fits]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_queries_fits includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_guarded_fits]
