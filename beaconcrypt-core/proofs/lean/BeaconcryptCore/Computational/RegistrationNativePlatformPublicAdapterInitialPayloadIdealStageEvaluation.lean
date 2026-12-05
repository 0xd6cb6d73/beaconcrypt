-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource
/-! One explicit interpreter carries the actual World, complete one-key reduction store and ordinary random replay state together. Its state packing is derived from the original saved source tree, rather than a supplied whole-run equality. -/
open CoreModels Aeneas OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys (ReductionState)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld (State)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler (Source Public Allowed)
variable {n : Nat} {A : Type}

abbrev SourceState (n : Nat) := State n × (ReductionState × ReceiveState)
abbrev IdealState (n : Nat) := State n × (ReductionState × RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.State)

noncomputable def component (decode : RawDecoder) (crypto : Pqxdh.Crypto) :
    QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT (ReductionState × ReceiveState) ProbComp) :=
  ((PqxdhRecordLiftCtxRandom.randomReplayImpl decode).mapStateTBase
    (AdaptiveCtxDynamicKnownKeys.reductionImpl crypto)).flattenStateT

noncomputable def source (decode : RawDecoder) (crypto : Pqxdh.Crypto) :
    QueryImpl (Source n) (StateT (SourceState n) ProbComp) :=
  ((component decode crypto).mapStateTBase
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.source).flattenStateT

noncomputable def publicComponent (decode : RawDecoder) :
    QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.Spec
      (StateT (ReductionState × RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.State) ProbComp) :=
  ((RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.handler decode).mapStateTBase
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordSource.publicReduction).flattenStateT

noncomputable def ideal (decode : RawDecoder) : QueryImpl (Public n) (StateT (IdealState n) ProbComp) :=
  ((publicComponent decode).mapStateTBase
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.publicHandler).flattenStateT

def project (before : SourceState n) : IdealState n :=
  (before.1,(before.2.1, RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project before.2.2))

def pack {History : Type} (result : (((A × State n) × ReductionState) × History)) :
    A × (State n × (ReductionState × History)) := (result.1.1.1,(result.1.1.2,(result.1.2,result.2)))

/-- Packing the original source World client and ordinary one-key reduction preserves their entire joint result and state, including every original random draw. -/
theorem source_pack (decode : RawDecoder) (crypto : Pqxdh.Crypto) (work : OracleComp (Source n) A)
    (world : State n) (known : ReductionState) (history : ReceiveState) :
    pack <$> (simulateQ (PqxdhRecordLiftCtxRandom.randomReplayImpl decode)
      (AdaptiveCtxDynamicKnownKeys.wrapped crypto
        ((simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.source work).run world) known)).run history =
      (simulateQ (source decode crypto) work).run (world,(known,history)) := by
  rw [AdaptiveCtxDynamicKnownKeys.wrapped, simulateQ_mapStateTBase_run_eq_map_flattenStateT,
    simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  simp only [Functor.map_map, pack]
  exact id_map _

/-- The public ideal World client has the same full joint state packing, retaining its reduction instrumentation and cache. -/
theorem ideal_pack (decode : RawDecoder) (work : OracleComp (Public n) A)
    (world : State n) (known : ReductionState) (history : RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.State) :
    pack <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.handler decode)
      ((simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordSource.publicReduction
        ((simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.publicHandler work).run world)).run known)).run history =
      (simulateQ (ideal decode) work).run (world,(known,history)) := by
  rw [simulateQ_mapStateTBase_run_eq_map_flattenStateT, simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  simp only [Functor.map_map, pack]
  exact id_map _

/-- The entire admitted Stage source has the exact public ideal law on its full packed World/reduction state. The source certificate is the actual handler's derived certificate. -/
theorem program_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (work : OracleComp (Source n) A)
    (allowed : AllQueriesSatisfy work Allowed) (before : SourceState n) :
    Prod.map id project <$> (simulateQ (source decode crypto) work).run before =
      (simulateQ (ideal decode)
        (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.compile work allowed)).run (project before) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordSource.interpretation decode crypto
    ((simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.source work).run before.1)
    (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.program_safe work allowed before.1) before.2.1 before.2.2
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.program_compile] at actual
  have mapped := congrArg (Functor.map (pack (n := n) (A := A))) actual
  calc
    _ = (fun result => pack (result.1, RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project result.2)) <$>
      (simulateQ (PqxdhRecordLiftCtxRandom.randomReplayImpl decode)
        (AdaptiveCtxDynamicKnownKeys.wrapped crypto
          ((simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.source work).run before.1) before.2.1)).run before.2.2 := by
      rw [← source_pack decode crypto work before.1 before.2.1 before.2.2]
      simp only [Functor.map_map, pack, project, Prod.map, id_eq]
    _ = _ := by simpa only [Functor.map_map] using mapped
    _ = _ := ideal_pack decode _ before.1 before.2.1 _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.SourceState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.SourceState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.IdealState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.IdealState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.component' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.publicComponent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.publicComponent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.ideal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.pack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.pack

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.source_pack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.source_pack

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.ideal_pack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.ideal_pack

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.program_source
