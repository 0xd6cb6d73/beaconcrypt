-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx

/-! The flattened one-query handler of the initial ideal run. An arbitrary upper client is stacked over the actual Component Word, the directional cell service, the Known allocation counter and a supplied lower CTX implementation, all in one state, and this stack is exactly the original nested interpretation of the initial CTX run. The initial instance stacks the canonical initial client over the counted random CTX source of the record route (selected-seal and known-seal counters) and adds the record route's sticky escape receipt. The receipt marks an admitted challenge, that is the first challenge with admissible lengths, during which the known-seal counter grew, or the produced-frame journal grew while the selected-seal counter stayed the same. The bad predicate of the flattened state is the client's sticky stop flag or the escape receipt, and it is absorbing: every supported step keeps both. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom ClientExtends)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts escapeHandler escapeStep escape_result
  escape_absorbs)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (wordWith serviceWith knownWith)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (StateGI initialG)
open RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute (ctxDecode initial_grows)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)

/-- A supported stacked call returns an upper reply and upper state reached by the upper handler itself. -/
theorem stack_support {ιA ιB σ τ : Type} {A : OracleSpec ιA} {B : OracleSpec ιB}
    (outer : QueryImpl A (StateT σ (OracleComp B))) (inner : QueryImpl B (StateT τ ProbComp))
    (t : A.Domain) (before : σ × τ) (result : A.Range t × (σ × τ))
    (reached : result ∈ support ((stack outer inner t).run before)) :
    (result.1, result.2.1) ∈ support ((outer t).run before.1) := by
  rcases before with ⟨s, q⟩
  rw [stack_apply, support_map] at reached
  obtain ⟨z, hz, rfl⟩ := reached
  apply support_simulateQ_run'_subset inner ((outer t).run s) q
  rw [StateT.run'_eq, support_map]
  exact ⟨z, hz, rfl⟩

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.stack_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.stack_support

section Generic
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- An arbitrary upper client over the actual Component Word, cell service, Known counter and lower CTX source. -/
noncomputable def upperWith {J U T : Type} {upperSpec : OracleSpec J}
    (upper : QueryImpl upperSpec
      (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp)) :
    QueryImpl upperSpec (StateT (U × (State n source P KemSK × (Nat × T))) ProbComp) :=
  stack upper (wordWith cfg rootIndex target world stop direction ordinal implementation)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.upperWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.upperWith

/-- Exact operational reassociation of the nested upper, Word, cell, Known and lower interpretation. -/
theorem upper_run {J U T A : Type} {upperSpec : OracleSpec J}
    (upper : QueryImpl upperSpec
      (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp))
    (program : OracleComp upperSpec A) (client : U) (word : State n source P KemSK) (next : Nat) (lower : T) :
    (simulateQ implementation ((simulateQ Known.compiler
      (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        ((simulateQ (stack upper (wordQueries cfg rootIndex target)) program).run (client, word)))).run next)).run lower =
      (fun result => (((result.1, (result.2.1, result.2.2.1)), result.2.2.2.1), result.2.2.2.2)) <$>
        (simulateQ (upperWith cfg rootIndex target world stop direction ordinal upper implementation) program).run
          (client, (word, (next, lower))) := by
  simp only [upperWith, wordWith, serviceWith, knownWith, stack,
    OracleComp.simulateQ_flattenStateT_run, ← QueryImpl.simulateQ_mapStateTBase_run,
    QueryImpl.simulateQ_compose, simulateQ_map, StateT.run_map, bind_pure_comp, Functor.map_map]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.upper_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.upper_run

end Generic

/-- The flattened initial state before the escape receipt: client, Word, Known counter, random CTX states and seal counters. -/
abbrev FlatCore (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  StateGI CellService.Handle source KemSK × (State n source P KemSK × (Nat × (RandomState × Counts)))

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.FlatCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.FlatCore

/-- The complete flattened initial state with its sticky escape receipt. -/
abbrev FlatStateI (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  FlatCore n source P KemSK × Bool

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.FlatStateI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.FlatStateI

/-- No challenge has been admitted yet. -/
def firstI {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (before : FlatCore n source P KemSK) : Bool := before.1.selected.isNone

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.firstI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.firstI

open Classical in
/-- A challenge Build with admissible lengths; every other query is quiet. -/
noncomputable def triggerI {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type} :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain →
      FlatCore n source P KemSK → Bool
  | .inl (.inr (.build _ left right)), _ =>
      decide (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)
  | _, _ => false

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.triggerI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.triggerI

/-- The length of the actual produced-frame journal of the Word. -/
def producedI {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (before : FlatCore n source P KemSK) : Nat :=
  before.2.1.1.1.server.world.world.produced.length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.producedI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.producedI

/-- The record route's whole-query escape condition at the initial client: an admitted challenge whose call issued a known-key seal, or produced a frame without a selected seal. -/
noncomputable def escapeI {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (before after : FlatCore n source P KemSK) : Bool :=
  escapeStep firstI triggerI (fun state => state.2.2.2.2.2) producedI (fun state => state.2.2.2.2.1) query before after

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.escapeI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.escapeI

/-- An escape mark is raised only by an admitted challenge Build: no challenge selected before, admissible lengths. -/
theorem escapeI_admitted {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (before after : FlatCore n source P KemSK) (marked : escapeI query before after = true) :
    before.1.selected = none ∧ ∃ session left right, query = .inl (.inr (.build session left right)) ∧
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right := by
  simp only [escapeI, escapeStep, Bool.and_eq_true] at marked
  obtain ⟨⟨fresh, fired⟩, _⟩ := marked
  refine ⟨Option.isNone_iff_eq_none.mp fresh, ?_⟩
  rcases query with (ordinary | ⟨session, left, right⟩) | request
  · simp [triggerI] at fired
  · exact ⟨session, left, right, rfl, by simpa [triggerI] using fired⟩
  · simp [triggerI] at fired

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.escapeI_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.escapeI_admitted

section Instance
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : Session budget) (world : CellService.World) (bit : Bool)

/-- The canonical initial client over the counted random CTX source at the first Server-to-Beacon cell. -/
noncomputable def innerI :
    QueryImpl (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK))
      (StateT (FlatCore n source P KemSK) ProbComp) :=
  upperWith cfg rootIndex target world (stopFrom .serverToBeacon 0) .serverToBeacon 0
    (initialG last (some target.2.val) bit) (countedCtx ctxDecode cfg.setup.source.crypto)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.innerI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.innerI

/-- The flattened initial handler: the counted initial stack with its sticky escape receipt. -/
noncomputable def initialFlat :
    QueryImpl (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK))
      (StateT (FlatStateI n source P KemSK) ProbComp) :=
  escapeHandler (innerI cfg rootIndex target world bit) escapeI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.initialFlat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.initialFlat

/-- A supported flattened step is a supported step of the canonical initial client, with the receipt updated by the mark. -/
theorem flat_client
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (before : FlatStateI n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Range query ×
      FlatStateI n source P KemSK)
    (reached : result ∈ support ((initialFlat cfg rootIndex target world bit query).run before)) :
    (result.1, result.2.1.1) ∈ support ((initialG last (some target.2.val) bit query).run before.1.1) ∧
      result.2.2 = (before.2 || escapeI query before.1 result.2.1) := by
  obtain ⟨called, stamped⟩ := escape_result _ _ query before result reached
  exact ⟨stack_support _ _ query before.1 (result.1, result.2.1) called, stamped⟩

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.flat_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.flat_client

/-- Every supported flattened step extends the client core: the stop flag and the disclosure history only grow. -/
theorem flat_extends
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (before : FlatStateI n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Range query ×
      FlatStateI n source P KemSK)
    (reached : result ∈ support ((initialFlat cfg rootIndex target world bit query).run before)) :
    ClientExtends before.1.1.core result.2.1.1.core :=
  initial_grows last (some target.2.val) bit query before.1.1 (result.1, result.2.1.1)
    (flat_client cfg rootIndex target world bit query before result reached).1

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.flat_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.flat_extends

end Instance

/-- The bad predicate of the flattened initial state: the sticky stop flag or the escape receipt. -/
def badI {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (state : FlatStateI n source P KemSK) : Prop :=
  state.1.1.core.flag = true ∨ state.2 = true

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.badI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.badI

/-- The bad predicate is absorbing: every supported flattened step from a bad state reaches a bad state. -/
theorem badI_absorbs {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
    [AdapterSealPrimitive.Operations] {budget : PqxdhDeploymentInterface.Budget}
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : Session budget) (world : CellService.World) (bit : Bool)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (before : FlatStateI n source P KemSK) (bad : badI before)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Range query ×
      FlatStateI n source P KemSK)
    (reached : result ∈ support ((initialFlat cfg rootIndex target world bit query).run before)) :
    badI result.2 := by
  rcases bad with flagged | escaped
  · exact Or.inl ((flat_extends cfg rootIndex target world bit query before result reached).1 flagged)
  · exact Or.inr (escape_absorbs _ _ query before escaped result reached)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.badI_absorbs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.badI_absorbs

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore
