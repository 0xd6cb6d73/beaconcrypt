-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun

/-! The record ledger, actual Component Word, directional cell evaluation, Known allocation counter and counted random CTX source share one full state. The outer escape receipt is computed from the same complete adversary call. Erasure removes only the two counters and escape flag, retaining the actual client, Word and lower interpreter states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState randomCtx countedCtx)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts countCtx count_query escapeHandler escape_query)
open CtxRomAuth

private theorem stack_project {J K S T V : Type} {upperSpec : OracleSpec J} {lowerSpec : OracleSpec K}
    (upper : QueryImpl upperSpec (StateT S (OracleComp lowerSpec)))
    (left : QueryImpl lowerSpec (StateT T ProbComp)) (right : QueryImpl lowerSpec (StateT V ProbComp))
    (project : T → V)
    (same : ∀ q before, Prod.map id project <$> (left q).run before = (right q).run (project before))
    (query : upperSpec.Domain) (before : S × T) :
    Prod.map id (Prod.map id project) <$> (stack upper left query).run before =
      (stack upper right query).run (before.1, project before.2) := by
  rw [stack_apply, stack_apply]
  have exactRun := OracleComp.map_run_simulateQ_eq_of_query_map_eq left right project same
    ((upper query).run before.1) before.2
  simpa only [Functor.map_map, Prod.map, id_eq] using congrArg
    (fun work => (fun result => (result.1.1, (result.1.2, result.2))) <$> work) exactRun

abbrev AdversarySpec (source : RegistrationNativeMldsa.Source) (KemSK : Type) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P

abbrev CoreState (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK T : Type) :=
  StateG CellService.Handle source KemSK × (State n source P KemSK × (Nat × T))

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- The literal monotone Known compiler over the supplied lower CTX implementation. -/
noncomputable def knownWith {T : Type}
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp)) :
    QueryImpl Known.Spec (StateT (Nat × T) ProbComp) := stack Known.compiler implementation

/-- The actual directional cell service, without changing its complete known-key state. -/
noncomputable def serviceWith {T : Type}
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp)) :
    QueryImpl ServiceSpec (StateT (Nat × T) ProbComp) :=
  knownWith implementation ∘ₛ evaluateCells cfg.setup.source world stop direction ordinal

/-- The actual four-case Component Word dispatcher over the same lower service. -/
noncomputable def wordWith {T : Type}
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp)) :
    QueryImpl (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK)
      (StateT (State n source P KemSK × (Nat × T)) ProbComp) :=
  stack (wordQueries cfg rootIndex target)
    (serviceWith cfg world stop direction ordinal implementation)

/-- The full original ledger/read client over the actual Word and all actual lower states. -/
noncomputable def innerWith {T : Type}
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp))
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) :
    QueryImpl (AdversarySpec source KemSK) (StateT (CoreState n source P KemSK T) ProbComp) :=
  stack (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith draw
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto
    serverKid bounds (some target.2.val))
    (wordWith cfg rootIndex target world stop direction ordinal implementation)

/-- Exact full operational reassociation of the original record/Word run through cells, Known and the same lower handler. -/
theorem inner_run {T A : Type}
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp))
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (program : OracleComp (AdversarySpec source KemSK) A)
    (client : StateG CellService.Handle source KemSK) (word : State n source P KemSK) (next : Nat) (lower : T) :
    (simulateQ implementation ((simulateQ Known.compiler
      (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        ((simulateQ (stack
          (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith draw
            RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto
            serverKid bounds (some target.2.val)) (wordQueries cfg rootIndex target)) program).run
            (client, word)))).run next)).run lower =
      (fun result => (((result.1, (result.2.1, result.2.2.1)), result.2.2.2.1), result.2.2.2.2)) <$>
        (simulateQ (innerWith cfg rootIndex target world stop direction ordinal implementation draw serverKid bounds)
          program).run (client, (word, (next, lower))) := by
  simp only [innerWith, wordWith, serviceWith, knownWith, stack,
    OracleComp.simulateQ_flattenStateT_run, ← QueryImpl.simulateQ_mapStateTBase_run,
    QueryImpl.simulateQ_compose, simulateQ_map, StateT.run_map, bind_pure_comp, Functor.map_map]

/-- A lower state projection lifts through every actual layer with all other states retained. -/
theorem inner_project {T V : Type}
    (left : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp))
    (right : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT V ProbComp)) (project : T → V)
    (same : ∀ q before, Prod.map id project <$> (left q).run before = (right q).run (project before))
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (query : (AdversarySpec source KemSK).Domain)
    (before : CoreState n source P KemSK T) :
    Prod.map id (Prod.map id (Prod.map id (Prod.map id project))) <$>
      (innerWith cfg rootIndex target world stop direction ordinal left draw serverKid bounds query).run before =
      (innerWith cfg rootIndex target world stop direction ordinal right draw serverKid bounds query).run
        (before.1, (before.2.1, (before.2.2.1, project before.2.2.2))) := by
  unfold innerWith
  apply stack_project
  intro wordQuery wordBefore
  unfold wordWith
  apply stack_project
  intro serviceQuery serviceBefore
  unfold serviceWith
  change Prod.map id (Prod.map id project) <$>
    (simulateQ (knownWith left) (evaluateCells cfg.setup.source world stop direction ordinal serviceQuery)).run serviceBefore = _
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq (knownWith left) (knownWith right)
    (Prod.map id project) (stack_project Known.compiler left right project same)
    (evaluateCells cfg.setup.source world stop direction ordinal serviceQuery) serviceBefore

/-- The complete counted random record handler before its outer escape stamp. -/
noncomputable def innerFlat (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) :
    QueryImpl (AdversarySpec source KemSK)
      (StateT (CoreState n source P KemSK (RandomState × Counts)) ProbComp) :=
  innerWith cfg rootIndex target world stop direction ordinal
    (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
    draw serverKid bounds

/-- The ledger has not admitted its first test. -/
def first {T : Type} (before : CoreState n source P KemSK T) : Bool := before.1.ledger.ledger.test.isNone

open Classical in
/-- An adversary test has the original equal, nonempty lengths; every other command is quiet. -/
noncomputable def trigger {T : Type} : (AdversarySpec source KemSK).Domain → CoreState n source P KemSK T → Bool
  | .inl (.inr (.test _ left right)), _ => decide (PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
  | _, _ => false

/-- The actual reached produced-frame journal, separate from the independent directional CellService.World. -/
def produced {T : Type} (before : CoreState n source P KemSK T) : Nat :=
  before.2.1.1.1.server.world.world.produced.length

/-- The exact outer whole-query escape condition from entering and reached analysis counters. -/
noncomputable def escape (query : (AdversarySpec source KemSK).Domain)
    (before after : CoreState n source P KemSK (RandomState × Counts)) : Bool :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeStep first trigger
    (fun state => state.2.2.2.2.2) produced (fun state => state.2.2.2.2.1) query before after

/-- The complete record query with only its private sticky escape coordinate added. -/
noncomputable def recordFlat (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) :
    QueryImpl (AdversarySpec source KemSK)
      (StateT (CoreState n source P KemSK (RandomState × Counts) × Bool) ProbComp) :=
  escapeHandler (innerFlat cfg rootIndex target world stop direction ordinal draw serverKid bounds) escape

/-- Erase only the two analysis seal counters and the outer escape receipt. -/
def eraseAnalysis (before : CoreState n source P KemSK (RandomState × Counts) × Bool) :
    CoreState n source P KemSK RandomState :=
  (before.1.1, (before.1.2.1, (before.1.2.2.1, before.1.2.2.2.1)))

/-- The one-query erasure keeps every actual reply and all original complete states. -/
theorem erase_query (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (query : (AdversarySpec source KemSK).Domain)
    (before : CoreState n source P KemSK (RandomState × Counts) × Bool) :
    Prod.map id eraseAnalysis <$>
      (recordFlat cfg rootIndex target world stop direction ordinal draw serverKid bounds query).run before =
      (innerWith cfg rootIndex target world stop direction ordinal
        (randomCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
        draw serverKid bounds query).run (eraseAnalysis before) := by
  have dropEscape := escape_query
    (innerFlat cfg rootIndex target world stop direction ordinal draw serverKid bounds) escape query before
  have lifted := inner_project cfg rootIndex target world stop direction ordinal
    (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
    (randomCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
    Prod.fst (count_query _) draw serverKid bounds query before.1
  have mapped := congrArg (fun work =>
    Prod.map id (Prod.map id (Prod.map id (Prod.map id Prod.fst))) <$> work) dropEscape
  calc
    _ = Prod.map id (Prod.map id (Prod.map id (Prod.map id Prod.fst))) <$>
        (innerFlat cfg rootIndex target world stop direction ordinal draw serverKid bounds query).run before.1 := by
      have composition :
          (fun result : (AdversarySpec source KemSK).Range query ×
              (CoreState n source P KemSK (RandomState × Counts) × Bool) =>
            Prod.map id (Prod.map id (Prod.map id (Prod.map id Prod.fst)))
              (Prod.map id Prod.fst result)) = Prod.map id eraseAnalysis := rfl
      rw [Functor.map_map, composition] at mapped
      exact mapped
    _ = _ := lifted

/-- The same entire adaptive record run survives removal of both private instruments. -/
theorem erase_analysis {A : Type} (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (program : OracleComp (AdversarySpec source KemSK) A)
    (before : CoreState n source P KemSK (RandomState × Counts) × Bool) :
    Prod.map id eraseAnalysis <$>
      (simulateQ (recordFlat cfg rootIndex target world stop direction ordinal draw serverKid bounds) program).run before =
      (simulateQ (innerWith cfg rootIndex target world stop direction ordinal
        (randomCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
        draw serverKid bounds) program).run (eraseAnalysis before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ eraseAnalysis
    (erase_query cfg rootIndex target world stop direction ordinal draw serverKid bounds) program before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.CoreState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.CoreState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.knownWith' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.knownWith

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.wordWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.wordWith

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.innerWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.innerWith

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.inner_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.inner_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.inner_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.inner_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.innerFlat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.innerFlat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.produced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.produced

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.recordFlat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.recordFlat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.eraseAnalysis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.eraseAnalysis

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.erase_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.erase_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.erase_analysis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.erase_analysis

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.CoreState excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.knownWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.compiler]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.knownWith, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.evaluateCells]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.wordWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.wordQueries]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.innerWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.wordWith, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.inner_run includes [OracleComp.simulateQ_flattenStateT_run, QueryImpl.simulateQ_mapStateTBase_run]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.inner_project includes [OracleComp.map_run_simulateQ_eq_of_query_map_eq]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.innerFlat includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.innerWith, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.countedCtx]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.first excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.produced excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeStep, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.produced]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.recordFlat includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.innerFlat, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeHandler]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.eraseAnalysis excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.erase_query includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.inner_project, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_query]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.erase_analysis includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.erase_query, OracleComp.map_run_simulateQ_eq_of_query_map_eq]
