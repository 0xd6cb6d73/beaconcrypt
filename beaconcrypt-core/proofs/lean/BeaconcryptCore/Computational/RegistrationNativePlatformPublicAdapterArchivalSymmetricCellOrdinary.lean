-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion
import BeaconcryptCore.Computational.RegistrationNativePlatformMldsaProgram
/-! Actual ongoing World records use the same full76 cell service as current initial completion, with their literal dynamic writer/reserve and complete native/CTX counters. Production specialization recovers the original ordinary source; hidden-cell distribution replacement remains separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftWorld (State Primitive produce)
open PqxdhJointKdf PqxdhJointKdfGame
variable {n : Nat} {I KemSK Reader Response E P Value : Type} {base : OracleSpec I}
variable {m : Type → Type} [Monad m] [LawfulMonad m]

noncomputable def primitives (coins : QueryImpl unifSpec m) (cells : QueryImpl JointKdfRO m)
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → m (core.result.Result Unit E)) : QueryImpl RawCtxMixedOwner.NativeSpec (StateT Primitive m)
  | .inl request => fun before => do
      let output ← cells (RawCtxKdfRequestTable.address request)
      pure (RawCtxKdfRequestTable.fullResponse output,
        RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive before)
  | .inr (.inr (.inr (.inr frame))) => fun before => do
      let output ← RegistrationNativePlatformOrdinaryWriter.write reserve frame
      pure (output, RegistrationNativePlatformOrdinaryWorld.chargeWriter before)
  | query => fun before => simulateQ coins ((PqxdhRecordLiftWorld.primitives setup codec query).run before)

noncomputable def serverStep (coins : QueryImpl unifSpec m) (cells : QueryImpl JointKdfRO m)
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → m (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain) :
    StateT (State n) m (RawCtxServerMixed.SourceSpec.Range query) := fun before =>
  match before.server with
  | none => match query with
      | .inl _ => pure (none, before)
      | .inr _ => pure (.None, before)
  | some server => do
      let result ← (simulateQ (primitives coins cells setup codec reserve) (PqxdhDeploymentNative.logged
        ((MldsaServerRouting.handler PqxdhRefinement.absBytes
          (fun _ => server.sender) route codec.frameRead query).run server.records))).run before.primitive
      pure (result.1.1.1, produce (PqxdhDeploymentNative.serverTag query) result.1.2
        { before with server := some { server with records := result.1.1.2 }, primitive := result.2 })

noncomputable def beaconStep (coins : QueryImpl unifSpec m) (cells : QueryImpl JointKdfRO m)
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → m (core.result.Result Unit E))
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) : StateT (State n) m (RawCtxMixedOwner.SourceSpec.Range query) := fun before =>
  match before.owners[owner]? with
  | none => pure (PqxdhDeploymentNative.absent query, before)
  | some phase => do
      let result ← (simulateQ (primitives coins cells setup codec reserve) (PqxdhDeploymentNative.logged
        ((PqxdhRecordLiftBeacon.handler codec.frameRead query).run ⟨phase, before.ownerRaw owner⟩))).run before.primitive
      pure (result.1.1.1, produce (PqxdhDeploymentNative.beaconTag owner) result.1.2
        { before with owners := before.owners.set owner result.1.1.2.phase
                      ownerRaw := Function.update before.ownerRaw owner result.1.1.2.rawAttempts
                      primitive := result.2 })

noncomputable def handler (coins : QueryImpl unifSpec m) (cells : QueryImpl JointKdfRO m)
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → m (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT (State n) m)
  | .inl created => fun before => simulateQ coins ((PqxdhRecordLiftWorld.initializeServer created).run before)
  | .inr (.inl query) => fun before => simulateQ coins ((PqxdhRecordLiftWorld.effects query).run before)
  | .inr (.inr (.inl (.inl pair))) => serverStep coins cells setup codec reserve route (.inl pair)
  | .inr (.inr (.inl (.inr raw))) => serverStep coins cells setup codec reserve route (.inr raw)
  | .inr (.inr (.inr (owner, .inl plaintext))) => beaconStep coins cells setup codec reserve owner (.inl plaintext)
  | .inr (.inr (.inr (owner, .inr raw))) => beaconStep coins cells setup codec reserve owner (.inr raw)

noncomputable def guarded (coins : QueryImpl unifSpec m) (cells : QueryImpl JointKdfRO m)
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → m (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT (State n) m) :=
  fun query before => match CborRecordWorldClient.refusal query (CborRecordWorldCursor.worldShell before) with
  | some reply => pure (reply, before)
  | none => (handler coins cells setup codec reserve route query).run before

/-- Production shared cells recover the full actual dynamic ordinary primitive, preserving every external writer effect and original primitive counter/cache. -/
theorem primitives_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    primitives RegistrationNativePlatformMldsaProgram.coins (fun address => pure (productionStream setup.source.crypto address)) setup codec reserve =
      RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve := by
  funext query before
  rcases query with request | (request | (request | (request | frame)))
  · simp only [primitives, pure_bind, RawCtxKdfRequestTable.fullResponse_source]
    rfl
  · simp only [primitives, RegistrationNativePlatformMldsaProgram.lift_coins,
      RegistrationNativePlatformOrdinaryWorld.primitives]
  · simp only [primitives, RegistrationNativePlatformMldsaProgram.lift_coins,
      RegistrationNativePlatformOrdinaryWorld.primitives]
  · simp only [primitives, RegistrationNativePlatformMldsaProgram.lift_coins,
      RegistrationNativePlatformOrdinaryWorld.primitives]
  · rfl

/-- The complete source Server record step retains its actual owner, optional reply, logged attempts, failed writer effects and native/CTX poststate with shared cells. -/
theorem server_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) :
    serverStep (n := n) RegistrationNativePlatformMldsaProgram.coins
      (fun address => pure (productionStream setup.source.crypto address)) setup codec reserve route query =
      RegistrationNativePlatformOrdinaryWorld.serverStep setup codec reserve route query := by
  unfold serverStep RegistrationNativePlatformOrdinaryWorld.serverStep
  rw [primitives_source]
  rfl

/-- The complete source Beacon record step retains its actual indexed owner, raw-attempt history, dynamic writer and all operational counters under production cells. -/
theorem beacon_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) :
    beaconStep (n := n) RegistrationNativePlatformMldsaProgram.coins
      (fun address => pure (productionStream setup.source.crypto address)) setup codec reserve owner query =
      RegistrationNativePlatformOrdinaryWorld.beaconStep setup codec reserve owner query := by
  unfold beaconStep RegistrationNativePlatformOrdinaryWorld.beaconStep
  rw [primitives_source]
  rfl

/-- Initializers, administrative effects and both directions of ongoing source records share one cell service without changing any production World or external state. -/
theorem handler_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : (PqxdhRecordLiftInterface.WorldSpec n).Domain) :
    handler RegistrationNativePlatformMldsaProgram.coins
      (fun address => pure (productionStream setup.source.crypto address)) setup codec reserve route query =
      RegistrationNativePlatformOrdinaryWorld.handler setup codec reserve route query := by
  rcases query with created | (query | ((pair | raw) | ⟨owner, plaintext | raw⟩))
  · simp only [handler, RegistrationNativePlatformMldsaProgram.lift_coins,
      RegistrationNativePlatformOrdinaryWorld.handler]
    rfl
  · simp only [handler, RegistrationNativePlatformMldsaProgram.lift_coins,
      RegistrationNativePlatformOrdinaryWorld.handler]
    rfl
  · exact server_source setup codec reserve route (.inl pair)
  · exact server_source setup codec reserve route (.inr raw)
  · exact beacon_source setup codec reserve owner (.inl plaintext)
  · exact beacon_source setup codec reserve owner (.inr raw)

/-- The actual source admission guard retains every refusal and all accepted continuation effects; production cells recover the full existing guarded World interpreter. -/
theorem guarded_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder) :
    guarded (n := n) RegistrationNativePlatformMldsaProgram.coins
      (fun address => pure (productionStream setup.source.crypto address)) setup codec reserve route =
      RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route := by
  funext query before
  unfold guarded RegistrationNativePlatformOrdinaryWorld.guarded
  rw [handler_source]
  rfl

section Interpret
open RegistrationNativePlatformInterpret (state)
variable {J : Type} {spec : OracleSpec J}

private theorem writer_interpret (implementation : QueryImpl spec m)
    (reserve : Nat → OracleComp spec (core.result.Result Unit E)) (frame : RawCtxReceive.DecodedFrame) :
    simulateQ implementation (RegistrationNativePlatformOrdinaryWriter.write reserve frame) =
      RegistrationNativePlatformOrdinaryWriter.write (fun size => simulateQ implementation (reserve size)) frame := by
  unfold RegistrationNativePlatformOrdinaryWriter.write
  cases RegistrationNativePlatformOrdinaryWriter.capacity frame with
  | none => rfl
  | some size =>
    rw [simulateQ_bind]
    apply bind_congr
    intro result
    cases result <;> rfl

/-- Interpretation threads the same cell service through the actual primitive counter update and preserves every ordinary native and dynamic writer effect. -/
theorem primitives_interpret (implementation : QueryImpl spec m)
    (coins : QueryImpl unifSpec (OracleComp spec)) (cells : QueryImpl JointKdfRO (OracleComp spec))
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → OracleComp spec (core.result.Result Unit E)) (query : RawCtxMixedOwner.NativeSpec.Domain) :
    state implementation (primitives coins cells setup codec reserve query) =
      primitives (fun query => simulateQ implementation (coins query)) (fun query => simulateQ implementation (cells query))
        setup codec (fun size => simulateQ implementation (reserve size)) query := by
  funext before
  rcases query with request | (request | (request | (request | frame)))
  · simp only [state, primitives, StateT.run, simulateQ_bind, simulateQ_pure]
  · simp only [state, primitives, StateT.run, ← QueryImpl.simulateQ_compose]
    rfl
  · simp only [state, primitives, StateT.run, ← QueryImpl.simulateQ_compose]
    rfl
  · simp only [state, primitives, StateT.run, ← QueryImpl.simulateQ_compose]
    rfl
  · simp only [state, primitives, StateT.run, simulateQ_bind, simulateQ_pure, writer_interpret]

private theorem primitive_program_interpret (implementation : QueryImpl spec m)
    (coins : QueryImpl unifSpec (OracleComp spec)) (cells : QueryImpl JointKdfRO (OracleComp spec))
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → OracleComp spec (core.result.Result Unit E))
    (work : OracleComp RawCtxMixedOwner.NativeSpec Value) (before : Primitive) :
    simulateQ implementation ((simulateQ (primitives coins cells setup codec reserve) work).run before) =
      (simulateQ (primitives (fun query => simulateQ implementation (coins query))
        (fun query => simulateQ implementation (cells query)) setup codec
        (fun size => simulateQ implementation (reserve size))) work).run before := by
  exact simulateQ_StateT_compose (primitives coins cells setup codec reserve) implementation
    (primitives (fun query => simulateQ implementation (coins query))
      (fun query => simulateQ implementation (cells query)) setup codec
      (fun size => simulateQ implementation (reserve size)))
    (fun query prior => congrFun (primitives_interpret implementation coins cells setup codec reserve query) prior) work before

/-- Both source Server send/open branches retain their full logged attempts, World and dynamic allocator state when the shared cell interpreter is composed. -/
theorem server_interpret (implementation : QueryImpl spec m)
    (coins : QueryImpl unifSpec (OracleComp spec)) (cells : QueryImpl JointKdfRO (OracleComp spec))
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → OracleComp spec (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain) :
    state implementation (serverStep (n := n) coins cells setup codec reserve route query) =
      serverStep (fun query => simulateQ implementation (coins query))
        (fun query => simulateQ implementation (cells query)) setup codec
        (fun size => simulateQ implementation (reserve size)) route query := by
  funext before
  cases found : before.server with
  | none => cases query <;> simp only [state, serverStep, StateT.run, found, simulateQ_pure]
  | some server =>
    simp only [state, serverStep, StateT.run, found, simulateQ_bind, simulateQ_pure]
    congr 1
    exact primitive_program_interpret implementation coins cells setup codec reserve _ before.primitive


/-- Beacon record interpretation retains the same owner lookup, raw history, refused callbacks and complete source state with the shared cells. -/
theorem beacon_interpret (implementation : QueryImpl spec m)
    (coins : QueryImpl unifSpec (OracleComp spec)) (cells : QueryImpl JointKdfRO (OracleComp spec))
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → OracleComp spec (core.result.Result Unit E))
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) :
    state implementation (beaconStep (n := n) coins cells setup codec reserve owner query) =
      beaconStep (fun query => simulateQ implementation (coins query))
        (fun query => simulateQ implementation (cells query)) setup codec
        (fun size => simulateQ implementation (reserve size)) owner query := by
  funext before
  cases found : before.owners[owner]? with
  | none => simp only [state, beaconStep, StateT.run, found, simulateQ_pure]
  | some phase =>
    simp only [state, beaconStep, StateT.run, found, simulateQ_bind, simulateQ_pure]
    congr 1
    exact primitive_program_interpret implementation coins cells setup codec reserve _ before.primitive

/-- The full ongoing source World driver commutes with interpretation of native coins, dynamic allocation and the one shared full76 cell service. -/
theorem handler_interpret (implementation : QueryImpl spec m)
    (coins : QueryImpl unifSpec (OracleComp spec)) (cells : QueryImpl JointKdfRO (OracleComp spec))
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → OracleComp spec (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : (PqxdhRecordLiftInterface.WorldSpec n).Domain) :
    state implementation (handler coins cells setup codec reserve route query) =
      handler (fun query => simulateQ implementation (coins query))
        (fun query => simulateQ implementation (cells query)) setup codec
        (fun size => simulateQ implementation (reserve size)) route query := by
  rcases query with created | (query | ((pair | raw) | ⟨owner, plaintext | raw⟩))
  · funext before
    simp only [state, handler, StateT.run, ← QueryImpl.simulateQ_compose]
    rfl
  · funext before
    simp only [state, handler, StateT.run, ← QueryImpl.simulateQ_compose]
    rfl
  · exact server_interpret implementation coins cells setup codec reserve route (.inl pair)
  · exact server_interpret implementation coins cells setup codec reserve route (.inr raw)
  · exact beacon_interpret implementation coins cells setup codec reserve owner (.inl plaintext)
  · exact beacon_interpret implementation coins cells setup codec reserve owner (.inr raw)

/-- All original source admission guards commute with the same interpreter, including unchanged refusals and the complete accepted continuation. -/
theorem guarded_interpret (implementation : QueryImpl spec m)
    (coins : QueryImpl unifSpec (OracleComp spec)) (cells : QueryImpl JointKdfRO (OracleComp spec))
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → OracleComp spec (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : (PqxdhRecordLiftInterface.WorldSpec n).Domain) :
    state implementation (guarded coins cells setup codec reserve route query) =
      guarded (fun query => simulateQ implementation (coins query))
        (fun query => simulateQ implementation (cells query)) setup codec
        (fun size => simulateQ implementation (reserve size)) route query := by
  funext before
  cases found : CborRecordWorldClient.refusal query (CborRecordWorldCursor.worldShell before) with
  | some reply => simp only [state, guarded, StateT.run, found, simulateQ_pure]
  | none =>
    simpa only [state, guarded, StateT.run, found] using
      congrFun (handler_interpret implementation coins cells setup codec reserve route query) before

end Interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.primitives_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.primitives_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.server_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.server_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.beacon_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.handler_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.handler_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.guarded_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.guarded_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.primitives_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.primitives_interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.server_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.server_interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.beacon_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.beacon_interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.handler_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.handler_interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.guarded_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.guarded_interpret

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary
