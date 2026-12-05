-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsNativeFrames
/-! Complete native World records match the directional production controllers with all tagged frames, stored routing data, primitive effects and reached platform retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (backend)
variable {I KemSK P E Reader Response : Type} {base : OracleSpec I}
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat}
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before
/-- Every actual Server World record callback is the production interpretation of the cell-parametric step. -/
theorem world_server_native (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain) (before : WorldH n) (previous : P) :
    ((RegistrationNativePlatformOrdinaryWorld.serverStep setup codec reserve route query).run (native (renderKernel setup.source root) before)).run previous =
      (fun result => ((result.1.1, native (renderKernel setup.source root) result.1.2), result.2)) <$>
        ((serverStepH (productionCell setup.source root) (backend setup codec reserve) route codec.frameRead query).run before).run previous := by
  cases found : before.server with
  | none => cases query <;> simp only [RegistrationNativePlatformOrdinaryWorld.serverStep, serverStepH,
      native, found, Option.map_none, StateT.run, map_pure] <;> rfl
  | some server =>
    have joint := server_frame_source setup codec reserve root
      PqxdhRefinement.absBytes (fun _ : Unit => server.sender) route codec.frameRead query server.records before.primitive previous
    have published := congrArg (fun computation => (fun result =>
      ((result.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.serverTag query) result.2.2
        { native (renderKernel setup.source root) before with
          server := some { nativeServer (renderKernel setup.source root) server with records := result.1.1.2 },
          primitive := result.1.2 }), result.2.1)) <$> computation) joint
    simpa only [RegistrationNativePlatformOrdinaryWorld.serverStep, serverStepH, native, nativeServer,
      found, Option.map_some, StateT.run, StateT.run_bind, StateT.run_pure, bind_pure_comp,
      map_apply, Functor.map_map, Prod.map_def, id_eq, produceH, PqxdhRecordLiftWorld.produce] using published

/-- Every actual Beacon World record callback is the same production-interpreted cell-parametric step. -/
theorem world_beacon_native (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : RootOutput)
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) (before : WorldH n) (previous : P) :
    ((RegistrationNativePlatformOrdinaryWorld.beaconStep setup codec reserve owner query).run (native (renderKernel setup.source root) before)).run previous =
      (fun result => ((result.1.1, native (renderKernel setup.source root) result.1.2), result.2)) <$>
        ((beaconStepH (productionCell setup.source root) (backend setup codec reserve) codec.frameRead owner query).run before).run previous := by
  cases found : before.owners[owner]? with
  | none =>
    simp only [RegistrationNativePlatformOrdinaryWorld.beaconStep, beaconStepH, native,
      List.getElem?_map, found, Option.map_none, StateT.run, map_pure]
    rfl
  | some phase =>
    have joint := beacon_frame_source setup codec reserve root
      codec.frameRead query (phase, before.ownerRaw owner) before.primitive previous
    have published := congrArg (fun computation => (fun result =>
      ((result.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.beaconTag owner) result.2.2
        { native (renderKernel setup.source root) before with
          owners := (native (renderKernel setup.source root) before).owners.set owner result.1.1.2.phase
          ownerRaw := Function.update before.ownerRaw owner result.1.1.2.rawAttempts
          primitive := result.1.2 }), result.2.1)) <$> computation) joint
    simpa only [RegistrationNativePlatformOrdinaryWorld.beaconStep, beaconStepH, native,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.native,
      List.getElem?_map, found, Option.map_some, StateT.run, StateT.run_bind, StateT.run_pure,
      bind_pure_comp, map_apply, Functor.map_map, Prod.map_def, id_eq, produceH,
      PqxdhRecordLiftWorld.produce, List.map_set] using published


/-- Each actual ordinary-record query is the same cell-parametric query at production cells. -/
theorem world_record_native (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (query : (PqxdhRecordLiftInterface.RecordSpec .O).Domain)
    (before : WorldH n) (previous : P) :
    ((RegistrationNativePlatformOrdinaryWorld.handler setup codec reserve route (.inr (.inr query))).run
      (native (renderKernel setup.source root) before)).run previous =
      (fun result => ((result.1.1, native (renderKernel setup.source root) result.1.2), result.2)) <$>
        ((worldRecordH (productionCell setup.source root) (backend setup codec reserve) route codec.frameRead query).run before).run previous := by
  rcases query with (input | raw) | ⟨owner, (plaintext | raw)⟩
  · exact world_server_native setup codec reserve root route (.inl input) before previous
  · exact world_server_native setup codec reserve root route (.inr raw) before previous
  · exact world_beacon_native setup codec reserve root owner (.inl plaintext) before previous
  · exact world_beacon_native setup codec reserve root owner (.inr raw) before previous

/-- Arbitrary adaptive record programs preserve the complete native World and dynamic platform state. -/
theorem world_program_native {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (PqxdhRecordLiftInterface.RecordSpec .O) Value)
    (before : WorldH n) (previous : P) :
    ((simulateQ (fun query => RegistrationNativePlatformOrdinaryWorld.handler setup codec reserve route (.inr (.inr query))) work).run
      (native (renderKernel setup.source root) before)).run previous =
      (fun result => ((result.1.1, native (renderKernel setup.source root) result.1.2), result.2)) <$>
        ((simulateQ (worldRecordH (productionCell setup.source root) (backend setup codec reserve) route codec.frameRead) work).run before).run previous := by
  induction work using OracleComp.inductionOn generalizing before previous with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [world_record_native setup codec reserve root route query before previous, bind_map_left]
    exact bind_congr fun result => ih result.1.1 result.1.2 result.2


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.world_server_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.world_server_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.world_beacon_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.world_beacon_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.world_record_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.world_record_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.world_program_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.world_program_native
