-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The actual Beacon and Server World record steps driven by one cell-parametric opaque kernel. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld
open RegistrationNativePlatformPublicAdapterLiveFsCellKernel (Kernel nativeKernel)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (CellSpec)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames backend)
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {I KemSK P E Reader Response : Type} {base : OracleSpec I}
abbrev World (n : Nat) := State n Kernel
abbrev M (n : Nat) (P : Type) := StateT (World n) (StateT P ProbComp)

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

def produce (tag : PqxdhDeploymentInterface.FrameTag) (frames : Frames) (before : World n) : World n :=
  { before with produced := before.produced ++ frames.map fun frame => (tag, frame) }

noncomputable def serverStep (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (cell : QueryImpl CellSpec (StateT (P × Frames) ProbComp))
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain) : M n P (RawCtxServerMixed.SourceSpec.Range query) := fun before previous =>
  match before.server with
  | none => match query with
      | .inl _ => pure ((none, before), previous)
      | .inr _ => pure ((.None, before), previous)
  | some server => (fun result => ((result.1.1.1, produce (PqxdhDeploymentNative.serverTag query) result.2.2
      { before with server := some { server with records := result.1.1.2 }, primitive := result.1.2 }), result.2.1)) <$>
      (((RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.server cell (backend setup codec reserve)
        PqxdhRefinement.absBytes (fun _ => server.sender) route codec.frameRead query).run server.records).run before.primitive).run (previous, [])

/-- Every actual Server World record callback is the production interpretation of the cell-parametric step. -/
theorem server_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain) (before : World n) (previous : P) :
    ((RegistrationNativePlatformOrdinaryWorld.serverStep setup codec reserve route query).run (native (nativeKernel setup.source start []) before)).run previous =
      (fun result => ((result.1.1, native (nativeKernel setup.source start []) result.1.2), result.2)) <$>
        ((serverStep setup codec reserve (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start) route query).run before).run previous := by
  cases found : before.server with
  | none => cases query <;> simp only [RegistrationNativePlatformOrdinaryWorld.serverStep, serverStep,
      native, found, Option.map_none, StateT.run, map_pure] <;> rfl
  | some server =>
    have joint := RegistrationNativePlatformPublicAdapterLiveFsCellKernelFrame.server_source setup codec reserve start
      PqxdhRefinement.absBytes (fun _ : Unit => server.sender) route codec.frameRead query server.records before.primitive previous
    have published := congrArg (fun computation => (fun result =>
      ((result.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.serverTag query) result.2.2
        { native (nativeKernel setup.source start []) before with
          server := some { nativeServer (nativeKernel setup.source start []) server with records := result.1.1.2 },
          primitive := result.1.2 }), result.2.1)) <$> computation) joint
    simpa only [RegistrationNativePlatformOrdinaryWorld.serverStep, serverStep, native, nativeServer,
      found, Option.map_some, StateT.run, StateT.run_bind, StateT.run_pure, bind_pure_comp,
      map_apply, Functor.map_map, Prod.map_def, id_eq, produce, PqxdhRecordLiftWorld.produce] using published

noncomputable def beaconStep (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (cell : QueryImpl CellSpec (StateT (P × Frames) ProbComp))
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) : M n P (RawCtxMixedOwner.SourceSpec.Range query) := fun before previous =>
  match before.owners[owner]? with
  | none => pure ((PqxdhDeploymentNative.absent query, before), previous)
  | some phase => (fun result => ((result.1.1.1, produce (PqxdhDeploymentNative.beaconTag owner) result.2.2
      { before with
        owners := before.owners.set owner result.1.1.2.1
        ownerRaw := Function.update before.ownerRaw owner result.1.1.2.2, primitive := result.1.2 }), result.2.1)) <$>
      (((RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.beacon cell (backend setup codec reserve) codec.frameRead query).run
          (phase, before.ownerRaw owner)).run before.primitive).run (previous, [])

/-- Every actual Beacon World record callback is the same production-interpreted cell-parametric step. -/
theorem beacon_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : RootOutput)
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) (before : World n) (previous : P) :
    ((RegistrationNativePlatformOrdinaryWorld.beaconStep setup codec reserve owner query).run (native (nativeKernel setup.source start []) before)).run previous =
      (fun result => ((result.1.1, native (nativeKernel setup.source start []) result.1.2), result.2)) <$>
        ((beaconStep setup codec reserve (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start) owner query).run before).run previous := by
  cases found : before.owners[owner]? with
  | none =>
    simp only [RegistrationNativePlatformOrdinaryWorld.beaconStep, beaconStep, native,
      List.getElem?_map, found, Option.map_none, StateT.run, map_pure]
    rfl
  | some phase =>
    have joint := RegistrationNativePlatformPublicAdapterLiveFsCellKernelFrame.beacon_source setup codec reserve start
      codec.frameRead query (phase, before.ownerRaw owner) before.primitive previous
    have published := congrArg (fun computation => (fun result =>
      ((result.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.beaconTag owner) result.2.2
        { native (nativeKernel setup.source start []) before with
          owners := (native (nativeKernel setup.source start []) before).owners.set owner result.1.1.2.phase
          ownerRaw := Function.update before.ownerRaw owner result.1.1.2.rawAttempts
          primitive := result.1.2 }), result.2.1)) <$> computation) joint
    simpa only [RegistrationNativePlatformOrdinaryWorld.beaconStep, beaconStep, native,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.native,
      List.getElem?_map, found, Option.map_some, StateT.run, StateT.run_bind, StateT.run_pure,
      bind_pure_comp, map_apply, Functor.map_map, Prod.map_def, id_eq, produce,
      PqxdhRecordLiftWorld.produce, List.map_set] using published


/-- The complete actual World can be represented exactly; this structural rebasing alone does not mark a protected lineage. -/
theorem world_rebase (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (start : RootOutput)
    (before : PqxdhRecordLiftWorld.State n) :
    native (nativeKernel source start [])
      (fromWorld RegistrationNativePlatformPublicAdapterLiveFsCellKernel.rebase before) = before :=
  world_roundtrip RegistrationNativePlatformPublicAdapterLiveFsCellKernel.rebase (nativeKernel source start [])
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernel.native_rebase source start []) before


noncomputable def handler (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (cell : QueryImpl CellSpec (StateT (P × Frames) ProbComp))
    (route : RawCtxServerRouting.SenderDecoder) : QueryImpl (PqxdhRecordLiftInterface.RecordSpec .O) (M n P)
  | .inl (.inl input) => serverStep setup codec reserve cell route (.inl input)
  | .inl (.inr raw) => serverStep setup codec reserve cell route (.inr raw)
  | .inr (owner, .inl plaintext) => beaconStep setup codec reserve cell owner (.inl plaintext)
  | .inr (owner, .inr raw) => beaconStep setup codec reserve cell owner (.inr raw)

/-- Each actual ordinary-record query is the same cell-parametric query at production cells. -/
theorem query_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (query : (PqxdhRecordLiftInterface.RecordSpec .O).Domain)
    (before : World n) (previous : P) :
    ((RegistrationNativePlatformOrdinaryWorld.handler setup codec reserve route (.inr (.inr query))).run
      (native (nativeKernel setup.source start []) before)).run previous =
      (fun result => ((result.1.1, native (nativeKernel setup.source start []) result.1.2), result.2)) <$>
        ((handler setup codec reserve (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start) route query).run before).run previous := by
  rcases query with (input | raw) | ⟨owner, (plaintext | raw)⟩
  · exact server_source setup codec reserve start route (.inl input) before previous
  · exact server_source setup codec reserve start route (.inr raw) before previous
  · exact beacon_source setup codec reserve start owner (.inl plaintext) before previous
  · exact beacon_source setup codec reserve start owner (.inr raw) before previous

/-- Arbitrary adaptive record programs preserve the complete native World and dynamic platform state. -/
theorem program_source {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (PqxdhRecordLiftInterface.RecordSpec .O) Value)
    (before : World n) (previous : P) :
    ((simulateQ (fun query => RegistrationNativePlatformOrdinaryWorld.handler setup codec reserve route (.inr (.inr query))) work).run
      (native (nativeKernel setup.source start []) before)).run previous =
      (fun result => ((result.1.1, native (nativeKernel setup.source start []) result.1.2), result.2)) <$>
        ((simulateQ (handler setup codec reserve (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start) route) work).run before).run previous := by
  induction work using OracleComp.inductionOn generalizing before previous with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [query_source setup codec reserve start route query before previous, bind_map_left]
    exact bind_congr fun result => ih result.1.1 result.1.2 result.2

#guard_full_output_values query_source includes [server_source, beacon_source]
#guard_full_output_values program_source includes [query_source]
#guard_full_output_values world_rebase includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernel.native_rebase, world_roundtrip]
#guard_full_output_values serverStep includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.server]
#guard_full_output_values beaconStep includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.beacon]
#guard_full_output_values server_source includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelFrame.server_source]
#guard_full_output_values beacon_source includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelFrame.beacon_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.World' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.World

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.M' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.M

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.produce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.produce

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.serverStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.serverStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.server_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.server_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.beaconStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.beaconStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.beacon_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.world_rebase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.world_rebase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.program_source
