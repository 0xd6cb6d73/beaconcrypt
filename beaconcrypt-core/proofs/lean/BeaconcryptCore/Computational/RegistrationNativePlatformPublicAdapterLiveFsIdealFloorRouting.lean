-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState

/-! Literal physical record dispatch, original length refusal, current-only masks and public Beacon routing preserve the installed Server peer floor. Every concrete driver and callback fact is supplied internally, including missing public and physical owners. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
open PqxdhRecordLiftInterface
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- Every actual physical Server or Beacon record branch retains the native Server floor. -/
theorem world (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) (query : RecordQuery)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (RecordSpec .O).Range query × State n source P KemSK)
    (reached : result ∈ support ((recordWorldQuery reserve route decode query).run before)) :
    ServerFloorH result.2.1.1 := by
  cases query with
  | inl operation =>
      cases operation with
      | inl request => exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.server_step reserve route decode (.inl request) before held result reached
      | inr raw => exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.server_step reserve route decode (.inr raw) before held result reached
  | inr request =>
      rcases request with ⟨owner, operation⟩
      cases operation with
      | inl plaintext => exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.beacon_step reserve decode owner (.inl plaintext) before held result reached
      | inr raw => exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.beacon_step reserve decode owner (.inr raw) before held result reached

/-- The actual public length guard retains the original refusal and every admitted physical floor. -/
theorem guarded (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) (query : RecordQuery)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (RecordSpec .O).Range query × State n source P KemSK)
    (reached : result ∈ support ((guardedRecordWord reserve route decode query).run before)) :
    ServerFloorH result.2.1.1 := by
  dsimp only [guardedRecordWord, StateT.run] at reached
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query)) (recordShell before.1.1.server.world.world) with
  | none =>
      simp only [refused] at reached
      exact world reserve route decode query before held result reached
  | some reply =>
      simp only [refused, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held

/-- The literal original post-callback Native mask keeps the already established actual guarded-record floor. -/
theorem finished (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) (query : RecordQuery)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (RecordSpec .O).Range query × State n source P KemSK)
    (reached : result ∈ support ((Component.finishNative (guardedRecordWord reserve route decode query)).run before)) :
    ServerFloorH result.2.1.1 := by
  dsimp only [Component.finishNative, StateT.run] at reached
  rw [support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact guarded reserve route decode query before held actual called

/-- The complete literal public record route preserves the floor, deriving Get and current-state facts internally. -/
theorem queries (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) (query : RecordQuery)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (RecordSpec .O).Range query × State n source P KemSK)
    (reached : result ∈ support ((recordQueries reserve route decode query).run before)) :
    ServerFloorH result.2.1.1 := by
  cases query with
  | inl operation => exact finished reserve route decode (.inl operation) before held result reached
  | inr request =>
      rcases request with ⟨owner, operation⟩
      cases operation with
      | inl plaintext =>
          simp only [recordQueries, StateT.run_bind, mem_support_bind_iff] at reached
          obtain ⟨current, got, continued⟩ := reached
          have currentFloor := (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.get_native before held current got).2
          cases selected : current.1.beacons[owner]? with
          | none =>
              simp only [selected] at continued
              subst result
              exact currentFloor
          | some beacon =>
              simp only [selected] at continued
              exact finished reserve route decode (.inr (beacon.worldOwner, .inl plaintext)) current.2 currentFloor result continued
      | inr raw =>
          simp only [recordQueries, StateT.run_bind, mem_support_bind_iff] at reached
          obtain ⟨current, got, continued⟩ := reached
          have currentFloor := (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.get_native before held current got).2
          cases selected : current.1.beacons[owner]? with
          | none =>
              simp only [selected] at continued
              subst result
              exact currentFloor
          | some beacon =>
              simp only [selected] at continued
              exact finished reserve route decode (.inr (beacon.worldOwner, .inr raw)) current.2 currentFloor result continued

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting.world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting.world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting.guarded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting.guarded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting.finished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting.finished

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting.queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting.queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting.world includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.server_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.beacon_step]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting.guarded includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting.world]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting.finished includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting.guarded]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting.queries includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting.finished, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.get_native]
