-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldRoutes
/-! Reified whole-World record execution with its actual production interpreter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldProgram
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld (World)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric
variable {n : Nat} {P I KemSK E Reader Response : Type} {base : OracleSpec I}

theorem server_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : PqxdhSecretInputKdf.RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : World n) (previous : P) :
    simulateQ (evaluate setup.source start)
      (((serverStep cellQuery (nativeBackend setup codec reserve) route codec.frameRead query).run before).run previous) =
      (((serverStep (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start)
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) route codec.frameRead query).run before).run previous) := by
  cases found : before.server with
  | none =>
    cases query <;> simp only [serverStep, StateT.run, found, simulateQ_pure]
  | some server =>
    simp only [serverStep, StateT.run, found, simulateQ_map]
    have routeEq := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldRoutes.server_source setup codec reserve start
      PqxdhRefinement.absBytes (fun _ => server.sender) route codec.frameRead query server.records before.primitive (previous, [])
    simp only [StateT.run] at routeEq
    rw [routeEq]

theorem beacon_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : PqxdhSecretInputKdf.RootOutput)
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) (before : World n) (previous : P) :
    simulateQ (evaluate setup.source start)
      (((beaconStep cellQuery (nativeBackend setup codec reserve) codec.frameRead owner query).run before).run previous) =
      (((beaconStep (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start)
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) codec.frameRead owner query).run before).run previous) := by
  cases found : before.owners[owner]? with
  | none => simp only [beaconStep, StateT.run, found, simulateQ_pure]
  | some phase =>
    simp only [beaconStep, StateT.run, found, simulateQ_map]
    have routeEq := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldRoutes.beacon_source setup codec reserve start
      codec.frameRead query (phase, before.ownerRaw owner) before.primitive (previous, [])
    simp only [StateT.run] at routeEq
    rw [routeEq]

/-- Each reified World query interprets to the actual source operation. -/
theorem query_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : PqxdhSecretInputKdf.RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (query : (PqxdhRecordLiftInterface.RecordSpec .O).Domain)
    (before : World n) (previous : P) :
    simulateQ (evaluate setup.source start) (((recordClient setup codec reserve route query).run before).run previous) =
      (((RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.handler setup codec reserve
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start) route query).run before).run previous) := by
  rw [← handler_source setup codec reserve (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start) route]
  rcases query with (input | raw) | ⟨owner, (plaintext | raw)⟩
  · exact server_source setup codec reserve start route (.inl input) before previous
  · exact server_source setup codec reserve start route (.inr raw) before previous
  · exact beacon_source setup codec reserve start owner (.inl plaintext) before previous
  · exact beacon_source setup codec reserve start owner (.inr raw) before previous

/-- The full adaptive reified record program preserves the actual complete World and platform states. -/
theorem program_source {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : PqxdhSecretInputKdf.RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (PqxdhRecordLiftInterface.RecordSpec .O) Value)
    (before : World n) (previous : P) :
    simulateQ (evaluate setup.source start) (((simulateQ (recordClient setup codec reserve route) work).run before).run previous) =
      (((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.handler setup codec reserve
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start) route) work).run before).run previous) := by
  induction work using OracleComp.inductionOn generalizing before previous with
  | pure value => simp
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [query_source]
    exact bind_congr fun result => ih result.1.1 result.1.2 result.2

/-- The literal native World program is the production interpretation of the same opaque-cell client. -/
theorem actual_source {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : PqxdhSecretInputKdf.RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (PqxdhRecordLiftInterface.RecordSpec .O) Value)
    (before : World n) (previous : P) :
    ((simulateQ (fun query => RegistrationNativePlatformOrdinaryWorld.handler setup codec reserve route (.inr (.inr query))) work).run
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernel.nativeKernel setup.source start []) before)).run previous =
      (fun result => ((result.1.1, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernel.nativeKernel setup.source start []) result.1.2), result.2)) <$>
        simulateQ (evaluate setup.source start) (((simulateQ (recordClient setup codec reserve route) work).run before).run previous) := by
  rw [program_source]
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.program_source setup codec reserve start route work before previous

#guard_full_output_values query_source includes [server_source, beacon_source]
#guard_full_output_values program_source includes [query_source]
#guard_full_output_values actual_source includes [program_source, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.program_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldProgram.server_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldProgram.server_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldProgram.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldProgram.beacon_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldProgram.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldProgram.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldProgram.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldProgram.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldProgram.actual_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldProgram.actual_source
