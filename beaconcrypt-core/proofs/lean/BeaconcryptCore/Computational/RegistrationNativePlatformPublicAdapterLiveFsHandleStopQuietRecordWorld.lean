-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietRecordStorage
/-! The actual ordinary-record World controller retains source routing, stored owner state, produced frames and the reached primitive/platform state. Every native mask and absent/refused branch stays in the original callback chain. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))

/-- Actual Server steps keep missing-server results and all reached stored-peer/frame fields. -/
theorem server_step_quiet (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (world : WorldH n) (platform : P) :
    (((serverStepH cellH (nativeBackendH setup codec reserve) route decode query).run world).run platform).AllQueriesSatisfy NonReveal := by
  cases query with
  | inl input =>
    unfold serverStepH
    dsimp only [StateT.run]
    cases present : world.server with
    | none => exact allQueriesSatisfy_pure _ _
    | some server => exact quiet_map _ _ (server_record_quiet setup codec reserve PqxdhRefinement.absBytes
        (fun _ => server.sender) route decode (.inl input) server.records world.primitive (platform, []))
  | inr raw =>
    unfold serverStepH
    dsimp only [StateT.run]
    cases present : world.server with
    | none => exact allQueriesSatisfy_pure _ _
    | some server => exact quiet_map _ _ (server_record_quiet setup codec reserve PqxdhRefinement.absBytes
        (fun _ => server.sender) route decode (.inr raw) server.records world.primitive (platform, []))

/-- Actual Beacon steps retain the selected stored owner, raw attempts and every produced frame. -/
theorem beacon_step_quiet (decode : RawCtxReceive.FrameDecoder) (owner : Nat)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (world : WorldH n) (platform : P) :
    (((beaconStepH cellH (nativeBackendH setup codec reserve) decode owner query).run world).run platform).AllQueriesSatisfy NonReveal := by
  unfold beaconStepH
  dsimp only [StateT.run]
  cases present : world.owners[owner]? with
  | none => exact allQueriesSatisfy_pure _ _
  | some phase => exact quiet_map _ _ (beacon_record_quiet setup codec reserve decode query
      (phase, world.ownerRaw owner) world.primitive (platform, []))

/-- All four actual ordinary record commands use the original Server/Beacon World routes. -/
theorem record_client_quiet (route : RawCtxServerRouting.SenderDecoder)
    (query : (PqxdhRecordLiftInterface.RecordSpec .O).Domain) (world : WorldH n) (platform : P) :
    (((recordClientH setup codec reserve route query).run world).run platform).AllQueriesSatisfy NonReveal := by
  rcases query with query | ⟨owner, query⟩
  · cases query with
    | inl input => exact server_step_quiet setup codec reserve route codec.frameRead (.inl input) world platform
    | inr raw => exact server_step_quiet setup codec reserve route codec.frameRead (.inr raw) world platform
  · cases query with
    | inl plaintext => exact beacon_step_quiet setup codec reserve codec.frameRead owner (.inl plaintext) world platform
    | inr raw => exact beacon_step_quiet setup codec reserve codec.frameRead owner (.inr raw) world platform

/-- Original public frame refusal occurs before the real World record controller. -/
theorem guarded_record_quiet (route : RawCtxServerRouting.SenderDecoder)
    (query : (PqxdhRecordLiftInterface.RecordSpec .O).Domain) (world : WorldH n) (platform : P) :
    (((guardedRecordH setup codec reserve route query).run world).run platform).AllQueriesSatisfy NonReveal := by
  unfold guardedRecordH
  dsimp only [StateT.run]
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query)) (shellH world) with
  | some reply => exact allQueriesSatisfy_pure _ _
  | none => exact record_client_quiet setup codec reserve route query world platform

/-- Actual record work returns both reached World and platform into the complete persistent state. -/
theorem record_work_quiet (route : RawCtxServerRouting.SenderDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (state : StateH n source P KemSK) :
    ((recordWorkH setup codec reserve route query).run state).AllQueriesSatisfy NonReveal := by
  apply native_quiet
  intro before
  exact quiet_map _ _ (guarded_record_quiet setup codec reserve route query before.server.world.world before.platform)

/-- Complete actual ordinary records keep public-to-physical owner routing and every native mask. -/
theorem record_quiet (route : RawCtxServerRouting.SenderDecoder)
    (query : (PqxdhRecordLiftInterface.RecordSpec .O).Domain) (state : StateH n source P KemSK) :
    ((recordH setup codec reserve route query).run state).AllQueriesSatisfy NonReveal := by
  rcases query with server | ⟨owner, request⟩
  · exact finish_native_quiet _ (record_work_quiet setup codec reserve route (.inl server)) state
  · cases request with
    | inl plaintext =>
      apply state_bind_quiet
      · exact get_quiet
      · intro current before
        cases found : current.beacons[owner]? with
        | none => exact allQueriesSatisfy_pure _ _
        | some selected =>
          exact finish_native_quiet _
            (record_work_quiet setup codec reserve route (.inr (selected.worldOwner, .inl plaintext))) before
    | inr raw =>
      apply state_bind_quiet
      · exact get_quiet
      · intro current before
        cases found : current.beacons[owner]? with
        | none => exact allQueriesSatisfy_pure _ _
        | some selected =>
          exact finish_native_quiet _
            (record_work_quiet setup codec reserve route (.inr (selected.worldOwner, .inr raw))) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.server_step_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.server_step_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_step_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_step_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.record_client_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.record_client_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.guarded_record_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.guarded_record_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.record_work_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.record_work_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.record_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.record_quiet
