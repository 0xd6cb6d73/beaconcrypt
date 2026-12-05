-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource
/-! Full operational initial-key journal through every actual canonical World callback, including current ordinary records and seed-table installation. Native uniform/primitive counters have the existing projection; the source effect ledger and complete protocol state/cache remain. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmWorldJournal
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (WorldSpec)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution (restore)
variable {n : Nat} {ι KemSK Reader Response A : Type} {base : OracleSpec ι}

private theorem frame_restore (before after : SourceState)
    (keeps : RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame.Keeps before after) :
    RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase after =
      { RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase before with cache := after.cache } := by
  change SourceState.mk _ _ _ = SourceState.mk _ _ _
  exact congrArg₂ (fun selected others => SourceState.mk selected others after.cache) keeps.1 keeps.2

variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder) (key : CtxKey)

noncomputable def compiled : QueryImpl (WorldSpec n) (StateT (State n) ProbComp) := fun query before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client setup codec route
        ((WorldSpec n).query query : OracleComp (WorldSpec n) _) before.1)).run before.2

noncomputable def actual : QueryImpl (WorldSpec n) (StateT (State n) ProbComp) := fun query before =>
  (fun result => (result.1,
    (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase result.2,
      { RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase before.2 with cache := result.2.primitive.2 }))) <$>
    (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical codec) route query).run (restore before.1 before.2.cache)

/-- The literal canonical World callback retains every operational journal coordinate, including failures/refusals, actual dynamic record work and seed-table installation. -/
theorem query_source (query : (WorldSpec n).Domain) (before : State n) :
    Prod.map id erase <$> (compiled setup codec route key query).run before =
      (actual setup codec route query).run (erase before) := by
  have marginal := (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client_source setup codec key
    RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode route ((WorldSpec n).query query : OracleComp (WorldSpec n) _)
    (restore before.1 before.2.cache) before.2).symm
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.erase_restore] at marginal
  let rebuild := fun result : ((WorldSpec n).Range query ×
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n × CtxRO.QueryCache)) =>
    (result.1, (result.2.1,
      { RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase before.2 with cache := result.2.2 }))
  have mapped := congrArg (Functor.map rebuild) marginal
  simp only [Functor.map_map, rebuild, StateT.run, restore, simulateQ_spec_query] at mapped
  unfold compiled actual
  simp only [StateT.run, Functor.map_map, Prod.map, id_eq, erase]
  trans (fun result => (result.1.1,
    (result.1.2, { RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase before.2 with cache := result.2.cache }))) <$>
      (simulateQ (sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client setup codec route
          ((WorldSpec n).query query : OracleComp (WorldSpec n) _) before.1)).run before.2
  · simp only [map_eq_bind_pure_comp]
    apply bind_congr_of_forall_mem_support
    intro result supported
    have keeps := RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame.program true
      RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key _
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.client_bound setup codec route _ before.1)
      before.2 result supported
    dsimp only [Function.comp_apply]
    rw [frame_restore before.2 result.2 keeps]
  · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase,
      AdaptiveCtxSharedModes.replaceEntryPublic, restore, StateT.run] using mapped


/-- Every adaptive canonical World program retains the complete operational journal beside its literal source protocol state, actual effect ledger and shared cache. -/
theorem program_source (work : OracleComp (WorldSpec n) A) (before : State n) :
    Prod.map id erase <$>
      (simulateQ (compiled setup codec route key) work).run before =
      (simulateQ (actual setup codec route) work).run (erase before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ erase (query_source setup codec route key) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmWorldJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmWorldJournal.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmWorldJournal.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmWorldJournal.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmWorldJournal.program_source
