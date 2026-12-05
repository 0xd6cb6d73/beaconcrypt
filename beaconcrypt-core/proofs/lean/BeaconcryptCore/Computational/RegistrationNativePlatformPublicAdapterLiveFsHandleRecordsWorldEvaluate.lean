-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsRoutesEvaluate
/-! Each complete direction-indexed World record evaluates through the actual production callbacks while preserving all World fields, platform effects and produced frames. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
variable {P : Type}
variable {I KemSK E Reader Response : Type}
variable {n : Nat} {base : OracleSpec I}
theorem world_server_evaluate (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : PqxdhSecretInputKdf.RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : WorldH n) (previous : P) :
    simulateQ (CellService.worldZero setup.source root)
      (((serverStepH cellH (nativeBackendH setup codec reserve) route codec.frameRead query).run before).run previous) =
      (((serverStepH (productionCell setup.source root)
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) route codec.frameRead query).run before).run previous) := by
  cases found : before.server with
  | none =>
    cases query <;> simp only [serverStepH, StateT.run, found, simulateQ_pure]
  | some server =>
    simp only [serverStepH, StateT.run, found, simulateQ_map]
    have routeEq := server_source setup codec reserve root
      PqxdhRefinement.absBytes (fun _ => server.sender) route codec.frameRead query server.records before.primitive (previous, [])
    simp only [StateT.run] at routeEq
    rw [routeEq]

theorem world_beacon_evaluate (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : PqxdhSecretInputKdf.RootOutput)
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) (before : WorldH n) (previous : P) :
    simulateQ (CellService.worldZero setup.source root)
      (((beaconStepH cellH (nativeBackendH setup codec reserve) codec.frameRead owner query).run before).run previous) =
      (((beaconStepH (productionCell setup.source root)
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) codec.frameRead owner query).run before).run previous) := by
  cases found : before.owners[owner]? with
  | none => simp only [beaconStepH, StateT.run, found, simulateQ_pure]
  | some phase =>
    simp only [beaconStepH, StateT.run, found, simulateQ_map]
    have routeEq := beacon_source setup codec reserve root
      codec.frameRead query (phase, before.ownerRaw owner) before.primitive (previous, [])
    simp only [StateT.run] at routeEq
    rw [routeEq]

/-- Each reified World query interprets to the actual source operation. -/
theorem world_record_evaluate (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : PqxdhSecretInputKdf.RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (query : (PqxdhRecordLiftInterface.RecordSpec .O).Domain)
    (before : WorldH n) (previous : P) :
    simulateQ (CellService.worldZero setup.source root) (((recordClientH setup codec reserve route query).run before).run previous) =
      (((worldRecordH (productionCell setup.source root)
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) route codec.frameRead query).run before).run previous) := by
  rcases query with (input | raw) | ⟨owner, (plaintext | raw)⟩
  · exact world_server_evaluate setup codec reserve root route (.inl input) before previous
  · exact world_server_evaluate setup codec reserve root route (.inr raw) before previous
  · exact world_beacon_evaluate setup codec reserve root owner (.inl plaintext) before previous
  · exact world_beacon_evaluate setup codec reserve root owner (.inr raw) before previous

/-- The full adaptive reified record program preserves the actual complete World and platform states. -/
theorem world_program_evaluate {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : PqxdhSecretInputKdf.RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (PqxdhRecordLiftInterface.RecordSpec .O) Value)
    (before : WorldH n) (previous : P) :
    simulateQ (CellService.worldZero setup.source root) (((simulateQ (recordClientH setup codec reserve route) work).run before).run previous) =
      (((simulateQ (worldRecordH (productionCell setup.source root)
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) route codec.frameRead) work).run before).run previous) := by
  induction work using OracleComp.inductionOn generalizing before previous with
  | pure value => simp
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [world_record_evaluate]
    exact bind_congr fun result => ih result.1.1 result.1.2 result.2


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.world_server_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.world_server_evaluate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.world_beacon_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.world_beacon_evaluate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.world_record_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.world_record_evaluate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.world_program_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.world_program_evaluate
