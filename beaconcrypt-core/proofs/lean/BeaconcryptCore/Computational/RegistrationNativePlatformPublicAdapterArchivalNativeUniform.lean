-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryExperiment
import BeaconcryptCore.Computational.RegistrationNativeKemBeaconCompiler
/-! Uniform-only projection preserves the actual corrected Native record routes, Beacon controllers, trusted primitives and dynamic Init publication, including absent owners and writer failures. This is a functional observation law used before cryptographic KEM transport, while actual resource bills retain their original counters. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeUniform
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

open PqxdhServerAuthExperiment (Setup Checks)
variable {n : Nat} {I KemSK P E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

def mask (before : Native) : Native :=
  RegistrationNativeKemServerState.toNative (RegistrationNativeKemServerState.mask
    (RegistrationNativeKemServerState.ofNative before)) before.pool

private theorem world_input (work : RegistrationNativePlatformOrdinaryWorld.M n P Value) (before : Native)
    (same : Prod.map id RegistrationNativeKemWorldUniform.mask <$> work.run before.server.world.world.1 =
      Prod.map id RegistrationNativeKemWorldUniform.mask <$>
        work.run (RegistrationNativeKemWorldUniform.mask before.server.world.world.1)) :
    Prod.map id mask <$> (RegistrationNativePlatformOrdinaryExperiment.world work).run before =
      Prod.map id mask <$> (RegistrationNativePlatformOrdinaryExperiment.world work).run (mask before) := by
  have changed := congrArg (fun computation =>
    (fun result => (result.1, RegistrationNativePlatformOrdinaryExperiment.replaceWorld before result.2)) <$> computation) same
  simpa only [RegistrationNativePlatformOrdinaryExperiment.world,
    RegistrationNativePlatformOrdinaryExperiment.replaceWorld, StateT.run, Functor.map_map,
    mask, RegistrationNativeKemServerState.toNative, RegistrationNativeKemServerState.ofNative,
    RegistrationNativeKemServerState.mask, RegistrationNativeKemServerState.maskServer,
    RegistrationNativeKemWorldUniform.mask, Prod.map, id_eq] using changed

/-- Uniform-counter projection is idempotent and retains every operational source field. -/
theorem mask_idempotent (before : Native) : mask (mask before) = mask before := rfl

/-- Every actual ongoing Native send/receive route retains its full source/platform observation under uniform-only projection. -/
theorem record_input (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (selected : PqxdhRecordLiftInterface.RecordQuery)
    (before : Native) :
    Prod.map id mask <$> (RegistrationNativePlatformOrdinaryExperiment.record setup wire reserve route selected source).run before =
      Prod.map id mask <$> (RegistrationNativePlatformOrdinaryExperiment.record setup wire reserve route selected source).run (mask before) := by
  have owners : (mask before).beacons = before.beacons := rfl
  cases selected with
  | inl query =>
    exact world_input _ before
      (RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform.guarded_input setup
        (RegistrationNativeWire.ledgerCodec wire) reserve route _ before.server.world.world.1)
  | inr query =>
    rcases query with ⟨owner, query⟩
    cases query <;> cases found : before.beacons[owner]? with
    | none =>
        simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run, owners, found,
          map_pure, Prod.map, id_eq, mask_idempotent]
    | some selected =>
        simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run, owners, found]
        apply world_input
        exact RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform.guarded_input setup
          (RegistrationNativeWire.ledgerCodec wire) reserve route _ before.server.world.world.1

/-- Actual complete Beacon controllers retain the same owner, environment, private KEM pool and shared cache when only their analysis uniform count is projected. -/
theorem beacon_input (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (before : Native) :
    Prod.map id mask <$> (RegistrationNativeExperiment.beacon setup checks representation created work).run before =
      Prod.map id mask <$> (RegistrationNativeExperiment.beacon setup checks representation created work).run (mask before) := by
  have first := RegistrationNativeKemBeaconCompiler.beacon_source setup (RegistrationNativeWire.ledgerCodec wire)
    checks route source.verify representation created work before
  have second := RegistrationNativeKemBeaconCompiler.beacon_source setup (RegistrationNativeWire.ledgerCodec wire)
    checks route source.verify representation created work (mask before)
  have projected : RegistrationNativeKemAcceptCompiler.nativeProject (mask before) =
      RegistrationNativeKemAcceptCompiler.nativeProject before := rfl
  rw [projected] at second
  have same := congrArg (fun computation =>
    Prod.map id (fun current : RegistrationNativeKemServerState.State n source × PqxdhLiveKemBirth.Pool KemSK =>
      RegistrationNativeKemServerState.toNative current.1 current.2) <$> computation)
    (first.trans second.symm)
  simp only [Functor.map_map, Prod.map, id_eq, mask,
    RegistrationNativeKemAcceptCompiler.nativeProject, RegistrationNativeKemServerState.project] at same
  convert same using 1 <;> rfl

/-- Every actual trusted primitive preserves the full projected native state, including private KEM pool and generated Server observations. -/
theorem trusted_input (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (selected : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (before : Native) :
    Prod.map id mask <$> (RegistrationNativeExperiment.trusted setup checks representation created source selected).run before =
      Prod.map id mask <$> (RegistrationNativeExperiment.trusted setup checks representation created source selected).run (mask before) := by
  have first := RegistrationNativeKemBeaconCompiler.trusted_source setup (RegistrationNativeWire.ledgerCodec wire)
    checks route source.verify representation created selected before
  have second := RegistrationNativeKemBeaconCompiler.trusted_source setup (RegistrationNativeWire.ledgerCodec wire)
    checks route source.verify representation created selected (mask before)
  have projected : RegistrationNativeKemAcceptCompiler.nativeProject (mask before) =
      RegistrationNativeKemAcceptCompiler.nativeProject before := rfl
  rw [projected] at second
  have same := congrArg (fun computation =>
    Prod.map id (fun current : RegistrationNativeKemServerState.State n source × PqxdhLiveKemBirth.Pool KemSK =>
      RegistrationNativeKemServerState.toNative current.1 current.2) <$> computation)
    (first.trans second.symm)
  simp only [Functor.map_map, Prod.map, id_eq, mask,
    RegistrationNativeKemAcceptCompiler.nativeProject, RegistrationNativeKemServerState.project] at same
  convert same using 1 <;> rfl

private theorem lift_native_input (work : RegistrationNativeExperiment.M n KemSK source Value) (before : Native)
    (same : Prod.map id mask <$> work.run before = Prod.map id mask <$> work.run (mask before)) :
    Prod.map id mask <$>
      (RegistrationNativePlatformExperiment.liftNative (m := StateT P ProbComp)
        RegistrationNativePlatformMldsaProgram.coins work).run before =
      Prod.map id mask <$>
        (RegistrationNativePlatformExperiment.liftNative RegistrationNativePlatformMldsaProgram.coins work).run (mask before) := by
  funext previous
  simpa only [RegistrationNativePlatformExperiment.liftNative, RegistrationNativePlatformMldsaProgram.lift_coins,
    map_apply, StateT.run, StateT.lift, bind_pure_comp, Functor.map_map, Prod.map, id_eq] using
    congrArg (fun computation => (fun result => (result, previous)) <$> computation) same

/-- Dynamic Init writer callbacks and actual trusted primitives both retain the projected complete native state and the same shared platform outcome. -/
theorem bundle_query_input (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selected : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain) (before : Native) :
    Prod.map id mask <$>
      (RegistrationNativePlatformExperiment.bundleHandler RegistrationNativePlatformMldsaProgram.coins setup checks
        representation created source writer selected).run before =
      Prod.map id mask <$>
        (RegistrationNativePlatformExperiment.bundleHandler RegistrationNativePlatformMldsaProgram.coins setup checks
          representation created source writer selected).run (mask before) := by
  cases selected with
  | inl query =>
      exact lift_native_input _ before
        (trusted_input setup checks wire route representation created query before)
  | inr query =>
      funext previous
      simp only [RegistrationNativePlatformExperiment.bundleHandler, RegistrationNativePlatformExperiment.writer,
        map_apply, StateT.run, StateT.lift, bind_pure_comp, Functor.map_map, Prod.map, id_eq, mask_idempotent]

/-- Every adaptive native trusted/writer continuation retains the same complete projected native state and shared external platform. -/
theorem bundle_program_input (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) Value) (before : Native) :
    Prod.map id mask <$>
      (simulateQ (RegistrationNativePlatformExperiment.bundleHandler RegistrationNativePlatformMldsaProgram.coins
        setup checks representation created source writer) work).run before =
      Prod.map id mask <$>
        (simulateQ (RegistrationNativePlatformExperiment.bundleHandler RegistrationNativePlatformMldsaProgram.coins
          setup checks representation created source writer) work).run (mask before) := by
  let normalized : QueryImpl (RegistrationNativePlatformGenericBundle.Spec E n KemSK)
      (StateT Native (StateT P ProbComp)) := fun query current =>
    Prod.map id mask <$>
      (RegistrationNativePlatformExperiment.bundleHandler RegistrationNativePlatformMldsaProgram.coins
        setup checks representation created source writer query).run current
  have step : ∀ query current, Prod.map id mask <$>
      (RegistrationNativePlatformExperiment.bundleHandler RegistrationNativePlatformMldsaProgram.coins
        setup checks representation created source writer query).run current =
      (normalized query).run (mask current) := bundle_query_input setup checks wire route representation created writer
  have first := OracleComp.map_run_simulateQ_eq_of_query_map_eq _ normalized mask step work before
  have second := OracleComp.map_run_simulateQ_eq_of_query_map_eq _ normalized mask step work (mask before)
  exact first.trans second.symm

/-- The actual dynamic Beacon Init publication, including every writer refusal, retains its complete projected owner/environment and shared platform state. -/
theorem bundle_input (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (index : Nat) (before : Native) :
    Prod.map id mask <$>
      (RegistrationNativePlatformExperiment.bundle RegistrationNativePlatformMldsaProgram.coins setup checks
        representation created source writer index).run before =
      Prod.map id mask <$>
        (RegistrationNativePlatformExperiment.bundle RegistrationNativePlatformMldsaProgram.coins setup checks
          representation created source writer index).run (mask before) := by
  let work := (((RegistrationNativePlatformGenericBundle.program (n := n) E setup source index).run before.beacons).run
    (RegistrationWorldAgreementCompiler.erase before.server.world))
  let assemble (result : (((RustM (Option (alloc.vec.Vec Aeneas.Std.U8)) × RegistrationNativeBeaconFrontend.State source) ×
      RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) × Native)) :=
    ((do let optional ← result.1.1.1
         .ok (optional.map TranscriptAuthParts.absSlice)),
      { result.2 with
        beacons := result.1.1.2
        server := {result.2.server with world :=
          RegistrationWorldAgreementCompiler.join result.1.2 result.2.server.world.world.1} })
  have same := congrArg (Functor.map assemble)
    (bundle_program_input setup checks wire route representation created writer work before)
  simpa only [RegistrationNativePlatformExperiment.bundle, StateT.run, bind_pure_comp, Functor.map_map,
    mask, RegistrationNativeKemServerState.toNative, RegistrationNativeKemServerState.ofNative,
    RegistrationNativeKemServerState.mask, RegistrationNativeKemServerState.maskServer,
    RegistrationNativeKemWorldUniform.mask, RegistrationWorldAgreementCompiler.erase,
    RegistrationWorldAgreementCompiler.join, work, assemble, Prod.map, id_eq] using same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeUniform.mask_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeUniform.mask_idempotent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeUniform.record_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeUniform.record_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeUniform.beacon_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeUniform.beacon_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeUniform.trusted_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeUniform.trusted_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeUniform.bundle_query_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeUniform.bundle_query_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeUniform.bundle_program_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeUniform.bundle_program_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeUniform.bundle_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeUniform.bundle_input
