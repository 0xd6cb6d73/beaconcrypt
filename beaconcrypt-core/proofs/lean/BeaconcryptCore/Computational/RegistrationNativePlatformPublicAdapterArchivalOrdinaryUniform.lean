-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWorld
import BeaconcryptCore.Computational.RegistrationNativeKemWorldRecordUniform
/-! The corrected dynamic ordinary writer and its shared external platform do not inspect the private uniform ledger. Removing only that analysis coordinate retains all actual primitive calls, caches, kernels, produced frames, writer failures and platform outcomes. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftWorld (State Primitive)
open RegistrationNativeKemWorldUniform (mask)
open RegistrationNativeKemWorldRecordUniform (primitiveMask)
variable {n : Nat} {I KemSK Reader Response P E Value : Type} {base : OracleSpec I}

/-- Actual dynamic writing and every real cryptographic leaf retain the same complete projected primitive/platform output. -/
theorem primitive_input (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (selected : RawCtxMixedOwner.NativeSpec.Domain) (before : Primitive) :
    Prod.map id primitiveMask <$>
      (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve selected).run before =
      Prod.map id primitiveMask <$>
        (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve selected).run (primitiveMask before) := by
  rcases selected with kdf | (sealing | (opening | (hash | frame)))
  all_goals funext previous
  all_goals first
    | simpa only [RegistrationNativePlatformOrdinaryWorld.primitives, map_apply, StateT.run, StateT.lift,
        bind_pure_comp, Functor.map_map, Prod.map, id_eq] using
        congrArg (fun computation => (fun result => (result, previous)) <$> computation)
          (RegistrationNativeKemWorldRecordUniform.primitive_input setup codec _ before)
    | simp only [map_apply, RegistrationNativePlatformOrdinaryWorld.primitives, StateT.run, bind_pure_comp, Functor.map_map, primitiveMask,
        RegistrationNativePlatformOrdinaryWorld.chargeWriter, Prod.map, id_eq]


/-- Arbitrary adaptive actual record primitive programs retain their same platform state, writer failures and shared cache under uniform-only projection. -/
theorem primitive_program_input (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (work : OracleComp RawCtxMixedOwner.NativeSpec Value) (before : Primitive) :
    Prod.map id primitiveMask <$>
      (simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) work).run before =
      Prod.map id primitiveMask <$>
        (simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) work).run (primitiveMask before) := by
  let normalized : QueryImpl RawCtxMixedOwner.NativeSpec (StateT Primitive (StateT P ProbComp)) :=
    fun query current => Prod.map id primitiveMask <$>
      (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve query).run current
  have step : ∀ query current, Prod.map id primitiveMask <$>
      (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve query).run current =
      (normalized query).run (primitiveMask current) := primitive_input setup codec reserve
  have first := OracleComp.map_run_simulateQ_eq_of_query_map_eq _ normalized primitiveMask step work before
  have second := OracleComp.map_run_simulateQ_eq_of_query_map_eq _ normalized primitiveMask step work (primitiveMask before)
  exact first.trans second.symm

/-- Actual Server routing retains the entire peer map, consumed kernel and frame log under the counter projection. -/
theorem server_input (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain) (state : State n) :
    Prod.map id mask <$> (RegistrationNativePlatformOrdinaryWorld.serverStep setup codec reserve route query).run state =
      Prod.map id mask <$> (RegistrationNativePlatformOrdinaryWorld.serverStep setup codec reserve route query).run (mask state) := by
  cases found : state.server with
  | none =>
      cases query <;> simp only [RegistrationNativePlatformOrdinaryWorld.serverStep, StateT.run, found,
        mask, map_pure, Prod.map, id_eq]
  | some server =>
      let work := PqxdhDeploymentNative.logged
        ((MldsaServerRouting.handler PqxdhRefinement.absBytes (fun _ => server.sender)
          route codec.frameRead query).run server.records)
      let assemble := fun (result : ((RawCtxServerMixed.SourceSpec.Range query ×
          RawCtxServerRouting.State Unit (Std.Array U8 151#usize)) × List PqxdhDeploymentNative.Frame) × Primitive) =>
        (result.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.serverTag query) result.1.2
          { state with server := some { server with records := result.1.1.2 }, primitive := result.2 })
      have law := congrArg (fun computation => assemble <$> computation)
        (primitive_program_input setup codec reserve work state.primitive)
      simpa only [RegistrationNativePlatformOrdinaryWorld.serverStep, StateT.run, found, mask, bind_pure_comp,
        Functor.map_map, Prod.map, id_eq, primitiveMask, PqxdhRecordLiftWorld.produce, work, assemble] using law


/-- Actual Beacon records retain owner phase, raw attempts, the consumed full kernel and produced frames. -/
theorem beacon_input (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) (state : State n) :
    Prod.map id mask <$> (RegistrationNativePlatformOrdinaryWorld.beaconStep setup codec reserve owner query).run state =
      Prod.map id mask <$> (RegistrationNativePlatformOrdinaryWorld.beaconStep setup codec reserve owner query).run (mask state) := by
  cases found : state.owners[owner]? with
  | none => simp only [RegistrationNativePlatformOrdinaryWorld.beaconStep, StateT.run, mask, found, map_pure, Prod.map, id_eq]
  | some phase =>
      let work := PqxdhDeploymentNative.logged
        ((PqxdhRecordLiftBeacon.handler codec.frameRead query).run ⟨phase, state.ownerRaw owner⟩)
      let assemble := fun (result : ((RawCtxMixedOwner.SourceSpec.Range query ×
          PqxdhRecordLiftBeacon.State) × List PqxdhDeploymentNative.Frame) × Primitive) =>
        (result.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.beaconTag owner) result.1.2
          { state with owners := state.owners.set owner result.1.1.2.phase
                       ownerRaw := Function.update state.ownerRaw owner result.1.1.2.rawAttempts
                       primitive := result.2 })
      have law := congrArg (fun computation => assemble <$> computation)
        (primitive_program_input setup codec reserve work state.primitive)
      simpa only [RegistrationNativePlatformOrdinaryWorld.beaconStep, StateT.run, mask, found, bind_pure_comp,
        Functor.map_map, Prod.map, id_eq, primitiveMask, PqxdhRecordLiftWorld.produce, work, assemble] using law


private theorem lift_input {A : Type} (work : StateT (State n) ProbComp A) (before : State n)
    (same : Prod.map id mask <$> work.run before = Prod.map id mask <$> work.run (mask before)) :
    Prod.map id mask <$> (RegistrationNativePlatformOrdinaryWorld.liftWorld (Platform := P) work).run before =
      Prod.map id mask <$> (RegistrationNativePlatformOrdinaryWorld.liftWorld (Platform := P) work).run (mask before) := by
  funext previous
  simpa only [RegistrationNativePlatformOrdinaryWorld.liftWorld, map_apply, StateT.run, StateT.lift,
    bind_pure_comp, Functor.map_map, Prod.map, id_eq] using
    congrArg (fun computation => (fun result => (result, previous)) <$> computation) same

/-- Every corrected dynamic ordinary World operation preserves its actual platform outcome under the private uniform-counter projection. -/
theorem handler_input (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (selected : (PqxdhRecordLiftInterface.WorldSpec n).Domain)
    (before : State n) :
    Prod.map id mask <$> (RegistrationNativePlatformOrdinaryWorld.handler setup codec reserve route selected).run before =
      Prod.map id mask <$> (RegistrationNativePlatformOrdinaryWorld.handler setup codec reserve route selected).run (mask before) := by
  cases selected with
  | inl created =>
    apply lift_input
    exact RegistrationNativeKemWorldRecordUniform.handler_input setup codec route (.inl created) before
  | inr selected => cases selected with
    | inl effect => exact lift_input _ before (RegistrationNativeKemWorldEffects.effects_input effect before)
    | inr record => cases record with
      | inl server => cases server with
        | inl pair => exact server_input setup codec reserve route (.inl pair) before
        | inr raw => exact server_input setup codec reserve route (.inr raw) before
      | inr beacon =>
          rcases beacon with ⟨owner, query⟩
          cases query with
          | inl plaintext => exact beacon_input setup codec reserve owner (.inl plaintext) before
          | inr raw => exact beacon_input setup codec reserve owner (.inr raw) before

/-- Literal outer admission reads only the public control shell, preserving rejected operations and every dynamic writer outcome. -/
theorem guarded_input (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (selected : (PqxdhRecordLiftInterface.WorldSpec n).Domain)
    (before : State n) :
    Prod.map id mask <$> (RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route selected).run before =
      Prod.map id mask <$> (RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route selected).run (mask before) := by
  have shell : CborRecordWorldCursor.worldShell (mask before) = CborRecordWorldCursor.worldShell before := rfl
  simp only [RegistrationNativePlatformOrdinaryWorld.guarded, StateT.run, shell]
  cases refused : CborRecordWorldClient.refusal selected (CborRecordWorldCursor.worldShell before) with
  | none => exact handler_input setup codec reserve route selected before
  | some reply => simp only [map_pure, Prod.map, id_eq, RegistrationNativeKemWorldUniform.mask_idempotent]

/-- Arbitrary adaptive interleavings of the actual corrected record World retain their full operational/platform observation when only the private uniform ledger is projected. -/
theorem guarded_program_input (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (PqxdhRecordLiftInterface.WorldSpec n) Value)
    (before : State n) :
    Prod.map id mask <$> (simulateQ (RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route) work).run before =
      Prod.map id mask <$> (simulateQ (RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route) work).run (mask before) := by
  let normalized : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT (State n) (StateT P ProbComp)) :=
    fun query current => Prod.map id mask <$>
      (RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route query).run current
  have step : ∀ query current, Prod.map id mask <$>
      (RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route query).run current =
      (normalized query).run (mask current) := guarded_input setup codec reserve route
  have first := OracleComp.map_run_simulateQ_eq_of_query_map_eq _ normalized mask step work before
  have second := OracleComp.map_run_simulateQ_eq_of_query_map_eq _ normalized mask step work (mask before)
  exact first.trans second.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform.primitive_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform.primitive_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform.primitive_program_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform.primitive_program_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform.server_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform.server_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform.beacon_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform.beacon_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform.handler_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform.handler_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform.guarded_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform.guarded_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform.guarded_program_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform.guarded_program_input
