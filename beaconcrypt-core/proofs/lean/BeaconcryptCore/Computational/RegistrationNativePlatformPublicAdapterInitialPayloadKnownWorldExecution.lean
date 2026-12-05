-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld
import BeaconcryptCore.Computational.RegistrationAgreementNestedState
/-! Counter projection is performed internally on the actual ordinary World. The saved adaptive client retains every protocol field, public-effect ledger and platform state, while the selected challenger alone owns its actual shared cache. No source-run or callback equality is an input to this compiler. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution
open PqxdhRecordLiftInterface
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld (State erase guarded)
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
variable {n : Nat} {P E ι KemSK Reader Response A : Type} {base : OracleSpec ι}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (project : X → Y) (work : StateT S m X) (before : S) :
    (project <$> work) before = (fun result => (project result.1, result.2)) <$> work before :=
  StateT.run_map project work before

abbrev View (n : Nat) (P : Type) := (State n × P) × CtxRO.QueryCache
abbrev Full (n : Nat) (P : Type) := (State n × P) × SourceState

def sourceView (before : PqxdhRecordLiftWorld.State n × P) : View n P :=
  ((erase before.1, before.2), before.1.primitive.2)

def project (before : Full n P) : View n P := (before.1, before.2.cache)

def restore (before : State n) (cache : CtxRO.QueryCache) : PqxdhRecordLiftWorld.State n :=
  ⟨before.server, before.owners, before.ownerRaw, before.produced,
    (⟨0, fun _ => 0, before.effects⟩, cache), before.seeds, before.used⟩

theorem erase_restore (before : State n) (cache : CtxRO.QueryCache) : erase (restore before cache) = before := rfl

noncomputable def source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder) :
    QueryImpl (WorldSpec n) (StateT (PqxdhRecordLiftWorld.State n × P) ProbComp) :=
  RegistrationAgreementNestedState.implementation (RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route)

noncomputable def projectedSource (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder) :
    QueryImpl (WorldSpec n) (StateT (View n P) ProbComp) := fun query before =>
  Prod.map id sourceView <$> (source setup codec reserve route query).run (restore before.1.1 before.2, before.1.2)

noncomputable def closed (setup : Setup base KemSK) (codec : Codec Reader Response)
    (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder) :
    QueryImpl (WorldSpec n) (StateT (Full n P) ProbComp) :=
  ((sourceImpl true decode setup.source.crypto key).mapStateTBase
    (guarded setup codec reserve route).flattenStateT).flattenStateT

noncomputable def client (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (before : State n × P) :
    OracleComp AdaptiveCtxDynamicKnownKeys.Spec (A × (State n × P)) :=
  (simulateQ (guarded setup codec reserve route).flattenStateT work).run before

/-- Actual source-body query transport reconstructs only omitted analysis counters internally. -/
theorem closed_query (setup : Setup base KemSK) (codec : Codec Reader Response)
    (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : (WorldSpec n).Domain) (before : Full n P) :
    Prod.map id project <$> (closed setup codec key decode reserve route query).run before =
      (projectedSource setup codec reserve route query).run (project before) := by
  have mapped := congrArg (fun computation =>
    (fun result => (result.1, ((result.2.1, result.2.2.1), result.2.2.2))) <$> computation)
    (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded_source setup codec key decode reserve route query
      (restore before.1.1 before.2.cache) before.1.2 before.2).symm
  simp only [closed, projectedSource, source, sourceView, project,
    QueryImpl.flattenStateT, QueryImpl.mapStateTBase, RegistrationAgreementNestedState.implementation,
    RegistrationAgreementNestedState.flatten, StateT.run, StateT.mk, simulateQ_map, map_apply, Functor.map_map,
    Prod.map_def, id_eq, restore, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase] at mapped ⊢
  convert mapped using 1

/-- Source counters are projected after the literal current callback, including on refusals and writer failures. -/
theorem query_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : (WorldSpec n).Domain) (before : PqxdhRecordLiftWorld.State n × P) (component : SourceState) :
    Prod.map id sourceView <$> (source setup codec reserve route query).run before =
      Prod.map id project <$> (closed setup codec key decode reserve route query).run
        ((erase before.1, before.2), { component with cache := before.1.primitive.2 }) := by
  have mapped := congrArg (fun computation =>
    (fun result => (result.1, ((result.2.1, result.2.2.1), result.2.2.2))) <$> computation)
    (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded_source setup codec key decode reserve route query
      before.1 before.2 component)
  simp only [closed, source, sourceView, project, QueryImpl.flattenStateT, QueryImpl.mapStateTBase,
    RegistrationAgreementNestedState.implementation, RegistrationAgreementNestedState.flatten,
    StateT.run, StateT.mk, simulateQ_map, map_apply, Functor.map_map, Prod.map_def, id_eq] at mapped ⊢
  convert mapped using 1

/-- Counter reconstruction follows from the literal callback law; no counter or whole-execution premise is supplied. -/
theorem source_query (setup : Setup base KemSK) (codec : Codec Reader Response)
    (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : (WorldSpec n).Domain) (before : PqxdhRecordLiftWorld.State n × P) :
    Prod.map id sourceView <$> (source setup codec reserve route query).run before =
      (projectedSource setup codec reserve route query).run (sourceView before) := by
  have actual := query_source setup codec key decode reserve route query before initialSource
  have projected := closed_query setup codec key decode reserve route query
    ((erase before.1, before.2), { initialSource with cache := before.1.primitive.2 })
  exact actual.trans projected

theorem source_program (setup : Setup base KemSK) (codec : Codec Reader Response)
    (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (before : PqxdhRecordLiftWorld.State n × P) :
    Prod.map id sourceView <$> (simulateQ (source setup codec reserve route) work).run before =
      (simulateQ (projectedSource setup codec reserve route) work).run (sourceView before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ sourceView
    (source_query setup codec key decode reserve route) work before

theorem closed_program (setup : Setup base KemSK) (codec : Codec Reader Response)
    (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (before : Full n P) :
    Prod.map id project <$> (simulateQ (closed setup codec key decode reserve route) work).run before =
      (simulateQ (projectedSource setup codec reserve route) work).run (project before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ project (closed_query setup codec key decode reserve route) work before

/-- The whole adaptive current ordinary World has the same source/platform/cache marginal under the constructed shared-cache client. -/
theorem complete (setup : Setup base KemSK) (codec : Codec Reader Response)
    (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (before : PqxdhRecordLiftWorld.State n × P) (component : SourceState) :
    Prod.map id sourceView <$> (simulateQ (source setup codec reserve route) work).run before =
      Prod.map id project <$> (simulateQ (closed setup codec key decode reserve route) work).run
        ((erase before.1, before.2), { component with cache := before.1.primitive.2 }) :=
  (source_program setup codec key decode reserve route work before).trans
    (closed_program setup codec key decode reserve route work
      ((erase before.1, before.2), { component with cache := before.1.primitive.2 })).symm

/-- The complete saved client is executable before the key/cache-owning interpreter is supplied. -/
theorem client_closed (setup : Setup base KemSK) (codec : Codec Reader Response)
    (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (before : Full n P) :
    (fun result => (result.1.1, (result.1.2, result.2.cache))) <$>
      (simulateQ (sourceImpl true decode setup.source.crypto key)
        (client setup codec reserve route work before.1)).run before.2 =
      Prod.map id project <$> (simulateQ (closed setup codec key decode reserve route) work).run before := by
  have saved := congrArg (fun computation =>
    (fun result => (result.1.1, (result.1.2, result.2.cache))) <$> computation)
    (OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
      (sourceImpl true decode setup.source.crypto key) (guarded setup codec reserve route).flattenStateT
      work before.1 before.2)
  simpa only [client, closed, Functor.map_map, Prod.map_def, id_eq, project] using saved

/-- Complete adaptive actual source record execution is the constructed key-free shared-cache client after explicit analysis-counter projection. -/
theorem client_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (before : PqxdhRecordLiftWorld.State n × P) (component : SourceState) :
    Prod.map id sourceView <$> (simulateQ (source setup codec reserve route) work).run before =
      (fun result => (result.1.1, (result.1.2, result.2.cache))) <$>
        (simulateQ (sourceImpl true decode setup.source.crypto key)
          (client setup codec reserve route work (erase before.1, before.2))).run
            { component with cache := before.1.primitive.2 } :=
  (complete setup codec key decode reserve route work before component).trans
    (client_closed setup codec key decode reserve route work
      ((erase before.1, before.2), { component with cache := before.1.primitive.2 })).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.erase_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.erase_restore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.closed_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.closed_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.source_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.source_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.source_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.source_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.closed_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.closed_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.complete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.client_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.client_closed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.client_source
