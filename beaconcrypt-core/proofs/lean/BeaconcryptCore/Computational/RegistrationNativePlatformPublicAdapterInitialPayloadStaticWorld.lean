-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWorldGuarded
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWorldReceive
/-! The public frontend already executes the actual terminal frame reservation in its persistent platform state. Its canonical World is compiled using an internal Unit platform and a derived always-successful local reservation, so no real reservation is duplicated. The complete canonical World state, including its effect ledger, is preserved up to the explicit native/uniform counter projection. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (WorldSpec)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution (sourceView)
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding erase
variable {n : Nat} {P E ι KemSK Reader Response A : Type} {base : OracleSpec ι}

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem lift_pure {X : Type} (value : X) :
    (StateT.lift (pure value : ProbComp X) : StateT P ProbComp X) = pure value := by
  funext previous
  change (pure value >>= fun result => pure (result, previous) : ProbComp _) = pure (value, previous)
  exact pure_bind _ _

def reserve : Nat → StateT P ProbComp (core.result.Result Unit E) := fun _ => pure (.Ok ())

private theorem gate_success {X : Type} (size : X → Nat) (value : Option X) :
    RegistrationNativePlatformOrdinaryGate.gate (reserve (P := P) (E := E)) size value = pure value := by
  cases value <;> simp only [RegistrationNativePlatformOrdinaryGate.gate, reserve, pure_bind]

private theorem after_success (work : StateT (PqxdhRecordLiftWorld.State n) ProbComp (Option RawCtxSourceSend.Encrypted)) :
    RegistrationNativePlatformOrdinaryWorldRouting.after (reserve (P := P) (E := E)) work =
      RegistrationNativePlatformOrdinaryWorld.liftWorld work := by
  funext before
  change (RegistrationNativePlatformOrdinaryWorldRouting.after reserve work).run before = _
  rw [RegistrationNativePlatformOrdinaryWorldRouting.after_run]
  simp only [gate_success, pure_bind, Prod.mk.eta, bind_pure]
  rfl

/-- The canonical World compiler uses no second actual reservation, for every guarded callback and every refusal. -/
theorem dynamic_static (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : (WorldSpec n).Domain) :
    RegistrationNativePlatformOrdinaryWorld.guarded setup codec (reserve (P := P) (E := E)) route query =
      RegistrationNativePlatformOrdinaryWorld.liftWorld
        (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical codec) route query) := by
  rcases query with created | effect | (⟨plaintext, keyId⟩ | raw) | ⟨owner, (plaintext | raw)⟩
  · rfl
  · rfl
  · rw [RegistrationNativePlatformOrdinaryWorldGuarded.server, after_success]
  · funext before
    simp only [RegistrationNativePlatformOrdinaryWorld.guarded]
    cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr (.inl (.inr raw)))) (CborRecordWorldCursor.worldShell before) with
    | some reply => simp only [StateT.run, refused, RegistrationNativePlatformOrdinaryWorld.liftWorld, CborRecordWorldSimulation.guarded, lift_pure]
    | none =>
      simp only [StateT.run, RegistrationNativePlatformOrdinaryWorld.handler]
      exact congrFun (RegistrationNativePlatformOrdinaryWorldReceive.server setup codec reserve route raw) before
  · rw [RegistrationNativePlatformOrdinaryWorldGuarded.beacon, after_success]
  · funext before
    simp only [RegistrationNativePlatformOrdinaryWorld.guarded]
    cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr (.inr (owner, .inr raw)))) (CborRecordWorldCursor.worldShell before) with
    | some reply => simp only [StateT.run, refused, RegistrationNativePlatformOrdinaryWorld.liftWorld, CborRecordWorldSimulation.guarded, lift_pure]
    | none =>
      simp only [StateT.run, RegistrationNativePlatformOrdinaryWorld.handler]
      exact congrFun (RegistrationNativePlatformOrdinaryWorldReceive.beacon setup codec reserve owner raw) before

/-- Projecting the internal Unit coordinate gives the literal canonical source callback, with its complete World state. -/
theorem source_query (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : (WorldSpec n).Domain)
    (before : PqxdhRecordLiftWorld.State n × Unit) :
    Prod.map id Prod.fst <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.source setup codec
        (reserve (P := Unit) (E := Unit)) route query).run before =
      (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical codec) route query).run before.1 := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.source,
    RegistrationAgreementNestedState.implementation, RegistrationAgreementNestedState.flatten,
    StateT.run, Functor.map_map, Prod.map_def, id_eq]
  rw [dynamic_static]
  simp only [RegistrationNativePlatformOrdinaryWorld.liftWorld, StateT.run, lift_apply,
    Functor.map_map, Prod.mk.eta, id_map']

/-- The static canonical World equality follows through arbitrary adaptive callbacks and all source outcomes. -/
theorem source_program (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A)
    (before : PqxdhRecordLiftWorld.State n × Unit) :
    Prod.map id Prod.fst <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.source setup codec
        (reserve (P := Unit) (E := Unit)) route) work).run before =
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical codec) route) work).run before.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (source_query setup codec route) work before

noncomputable def client (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n) :
    OracleComp AdaptiveCtxDynamicKnownKeys.Spec (A × RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n) :=
  (fun result => (result.1, result.2.1)) <$>
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.client setup codec (reserve (P := Unit) (E := Unit)) route work (before, ())

/-- The complete canonical World is the constructed key-free client. The real frame reservation stays in the caller's original public frontend. -/
theorem client_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (key : CtxKey) (decode : RawDecoder) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (before : PqxdhRecordLiftWorld.State n) (component : SourceState) :
    (fun result : A × PqxdhRecordLiftWorld.State n => (result.1, (erase result.2, result.2.primitive.2))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical codec) route) work).run before =
      (fun result => (result.1.1, (result.1.2, result.2.cache))) <$>
        (simulateQ (sourceImpl true decode setup.source.crypto key)
          (client setup codec route work (erase before))).run { component with cache := before.primitive.2 } := by
  have projected := congrArg (Functor.map (fun result : A × PqxdhRecordLiftWorld.State n =>
    (result.1, (erase result.2, result.2.primitive.2))))
    (source_program setup codec route work (before, ()))
  have compiled := congrArg (Functor.map (fun result : A × RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.View n Unit =>
    (result.1, (result.2.1.1, result.2.2))))
    (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.client_source setup codec key decode
      (reserve (P := Unit) (E := Unit)) route work (before, ()) component)
  simp only [Functor.map_map, Prod.map_def, id_eq, sourceView] at projected compiled
  have joined := projected.symm.trans compiled
  simpa only [client, simulateQ_map, StateT.run_map, Functor.map_map] using joined

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.dynamic_static' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.dynamic_static

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.source_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.source_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.source_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.source_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client_source
