-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection

/-! The projection of the flattened initial ideal state and the bit-free step premises. The client part keeps the stop core, the selected challenge, the public transcript and the source ordinal verbatim and replaces each private application entry by its length. The Word part is the layer-(a) projection of the erasure step at the initial payload view (length and eight-byte prefix), with the selected-seal and known-seal counters in its stamp coordinate. The escape receipt is kept verbatim, so the bad predicate (stop flag or escape) is a predicate of the projection and stays absorbing. Ordinary queries and reads never read the hidden bit, so both bits run the same handler on them.

The second part is the counter layout bridge to the erasure step. The flattened run counts selected and known-key seals after the random CTX state; the erasure step keeps an approved class stamp before it and pairs it with a query-local known-key flag. Dropping the flag and reordering the two lower coordinates maps one exactly onto the other, through the Known allocation compiler, the cell service and the Component Word. The counters are an approved class-dependent stamp, and along every supported paired run they never decrease and the known-key flag is raised only together with a strict increase of the known-seal counter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (StateGI)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore (FlatStateI initialFlat badI badI_absorbs)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)
open RegistrationNativePlatformPublicAdapterLiveFsIdealErasure (stampedStateProjection payloadKeep)

section Projection
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The client part (G): stop core, selected challenge, transcript and ordinal verbatim; private application entries by length. -/
def clientView (g : StateGI CellService.Handle source KemSK) :=
  (g.core, g.selected, g.transcript, g.application.map (fun entry => (entry.1, entry.2.map List.length)), g.sourceOrdinal)

/-- The Word part (W): the layer-(a) stamped projection at the initial payload view, with the counters as its stamp. -/
def wordProjection (x : State n source P KemSK × (Nat × (RandomState × Counts))) :=
  stampedStateProjection payloadKeep .serverToBeacon 0 (x.1, (x.2.1, (x.2.2.2, x.2.2.1)))

/-- The projection of the flattened initial state: client part, Word part and the escape receipt verbatim. -/
def piI (s : FlatStateI n source P KemSK) := (clientView s.1.1, wordProjection s.1.2, s.2)

/-- The carrier of the projected initial state. -/
abbrev TauI (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ViewType (piI (n := n) (source := source) (P := P) (KemSK := KemSK))

/-- The bad predicate on the projection: the sticky stop flag or the escape receipt. -/
def badT (tau : TauI n source P KemSK) : Prop := tau.1.1.flag = true ∨ tau.2.2 = true

instance badT_decidable (tau : TauI n source P KemSK) : Decidable (badT tau) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The bad predicate of the flattened state factors through the projection. -/
theorem bad_factors (s : FlatStateI n source P KemSK) : badT (piI s) ↔ badI s := Iff.rfl

end Projection

section Steps
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : Session budget) (world : CellService.World)

/-- Absorption premise: a supported step from a projected bad state reaches a projected bad state. -/
theorem flat_absorb (b : Bool)
    (q : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (s : FlatStateI n source P KemSK) (bad : badT (piI s)) :
    ∀ r ∈ support ((initialFlat cfg rootIndex target world b q).run s), badT (piI r.2) :=
  fun r reached => badI_absorbs cfg rootIndex target world b q s bad r reached

/-- An ordinary query runs the same flattened handler for both bits. -/
theorem flat_bit_ordinary (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (s : FlatStateI n source P KemSK) :
    (initialFlat cfg rootIndex target world false (.inl (.inl query))).run s =
      (initialFlat cfg rootIndex target world true (.inl (.inl query))).run s := rfl

/-- A read runs the same flattened handler for both bits. -/
theorem flat_bit_read (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (s : FlatStateI n source P KemSK) :
    (initialFlat cfg rootIndex target world false (.inr request)).run s =
      (initialFlat cfg rootIndex target world true (.inr request)).run s := rfl

/-- Ordinary step premise: both bits give the same masked projected one-query law. -/
theorem flat_step_ordinary (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (s : FlatStateI n source P KemSK) (_good : ¬ badT (piI s)) :
    maskOut badT <$> Prod.map id piI <$> (initialFlat cfg rootIndex target world false (.inl (.inl query))).run s =ᵈ
      maskOut badT <$> Prod.map id piI <$> (initialFlat cfg rootIndex target world true (.inl (.inl query))).run s := by
  rw [flat_bit_ordinary]

/-- Read step premise: both bits give the same masked projected one-query law. -/
theorem flat_step_read (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (s : FlatStateI n source P KemSK) (_good : ¬ badT (piI s)) :
    maskOut badT <$> Prod.map id piI <$> (initialFlat cfg rootIndex target world false (.inr request)).run s =ᵈ
      maskOut badT <$> Prod.map id piI <$> (initialFlat cfg rootIndex target world true (.inr request)).run s := by
  rw [flat_bit_read]

end Steps

section Bridge
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec VQuery)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts countStamp)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (wordWith serviceWith knownWith)
open RegistrationNativePlatformPublicAdapterLiveFsIdealErasure (stampedReduction stampedKnownReduction pairKnownSeen
  knownSeen ClassDependent sealClasses sealFlag known_class_exact)
open AdaptiveCtxReceive (RawDecoder)
/-- Drop the query-local known-key flag and put the counters after the random CTX state. -/
def liftLower (t : (Counts × Bool) × RandomState) : RandomState × Counts := (t.2, t.1.1)

/-- The counters depend only on the two seal classes of the query. -/
theorem count_classes (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) (counter : Counts) :
    countStamp query counter =
      (counter.1 + (if (sealClasses query).1 then 1 else 0), counter.2 + (if (sealClasses query).2 then 1 else 0)) := by
  rcases query with (((coin | (hash | input)) | raw) | ⟨slot, key, decode, ((coin | (hash | input)) | raw)⟩) <;>
    simp [countStamp, sealClasses, sealFlag, AdaptiveCtxDynamicKnownBounds.TargetClass, AdaptiveCtxQueryBounds.SourceSeal]

/-- The seal counters are an approved class-dependent stamp. -/
theorem count_class : ClassDependent countStamp := by
  intro left right classes counter
  rw [count_classes, count_classes, classes]

/-- One paired stamped CTX call is the counted CTX call after dropping the flag and reordering. -/
theorem paired_counted (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) (t : (Counts × Bool) × RandomState) :
    Prod.map id liftLower <$> (stampedReduction (pairKnownSeen countStamp) decode crypto query).run t =
      (countedCtx decode crypto query).run (liftLower t) := by
  simp only [stampedReduction, countedCtx, RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.countCtx,
    StateT.run, bind_pure_comp, Functor.map_map]
  rfl

/-- A lower state projection lifts through any stacked upper handler. -/
theorem stack_lower {ιA ιB σ τ₁ τ₂ : Type} {A : OracleSpec ιA} {B : OracleSpec ιB}
    (outer : QueryImpl A (StateT σ (OracleComp B))) (inner₁ : QueryImpl B (StateT τ₁ ProbComp))
    (inner₂ : QueryImpl B (StateT τ₂ ProbComp)) (f : τ₁ → τ₂)
    (same : ∀ q s, Prod.map id f <$> (inner₁ q).run s = (inner₂ q).run (f s))
    (q : A.Domain) (u : σ) (s : τ₁) :
    Prod.map id (Prod.map id f) <$> (stack outer inner₁ q).run (u, s) = (stack outer inner₂ q).run (u, f s) := by
  rw [stack_apply, stack_apply, ← OracleComp.map_run_simulateQ_eq_of_query_map_eq inner₁ inner₂ f same,
    Functor.map_map, Functor.map_map]
  rfl

/-- One paired stamped Known call is the counted Known call of the flattened run. -/
theorem known_paired (decode : RawDecoder) (crypto : Pqxdh.Crypto) (query : Known.Spec.Domain)
    (next : Nat) (t : (Counts × Bool) × RandomState) :
    Prod.map id (Prod.map id liftLower) <$> (stampedKnownReduction (pairKnownSeen countStamp) decode crypto query).run (next, t) =
      (knownWith (countedCtx decode crypto) query).run (next, liftLower t) :=
  stack_lower Known.compiler (stampedReduction (pairKnownSeen countStamp) decode crypto) (countedCtx decode crypto)
    liftLower (paired_counted decode crypto) query next t

section Word
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- One counted Word query of the flattened run is the paired stamped Word query of the erasure step, reassociated. -/
theorem word_paired (decode : RawDecoder) (crypto : Pqxdh.Crypto) (query : VQuery) (word : State n source P KemSK)
    (next : Nat) (t : (Counts × Bool) × RandomState) :
    (wordWith cfg rootIndex target world stop direction ordinal (countedCtx decode crypto) query).run (word, (next, liftLower t)) =
      (fun z => (z.1.1, (z.1.2, (z.2.1, liftLower z.2.2)))) <$>
        (simulateQ (stampedKnownReduction (pairKnownSeen countStamp) decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
            ((wordQueries cfg rootIndex target query).run word))).run (next, t) := by
  have lifted := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (stampedKnownReduction (pairKnownSeen countStamp) decode crypto) (knownWith (countedCtx decode crypto))
    (Prod.map id liftLower) (fun q s => known_paired decode crypto q s.1 s.2)
    (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((wordQueries cfg rootIndex target query).run word)) (next, t)
  simp only [wordWith, serviceWith, stack_apply, QueryImpl.simulateQ_compose]
  rw [show ((next, liftLower t) : Nat × (RandomState × Counts)) = Prod.map id liftLower (next, t) from rfl,
    ← lifted, Functor.map_map]
  rfl

end Word

/-- Along a paired run the counters stay at least `base`, and a raised flag means a strict known-seal increase. -/
def SeenInv (base : Nat) (c : Counts × Bool) : Prop := base ≤ c.1.2 ∧ (c.2 = true → base < c.1.2)

/-- One paired stamp keeps the invariant. -/
theorem seen_step (base : Nat) (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) (c : Counts × Bool)
    (inv : SeenInv base c) : SeenInv base (pairKnownSeen countStamp query c) := by
  obtain ⟨low, raised⟩ := inv
  simp only [SeenInv, pairKnownSeen, count_classes, knownSeen]
  cases (sealClasses query).2
  · simpa using And.intro low raised
  · simp
    omega

/-- Every supported paired Known run keeps the invariant. -/
theorem seen_run {A : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto) (base : Nat)
    (work : OracleComp Known.Spec A) (next : Nat) (t : (Counts × Bool) × RandomState) (inv : SeenInv base t.1) :
    ∀ z ∈ support ((simulateQ (stampedKnownReduction (pairKnownSeen countStamp) decode crypto) work).run (next, t)),
      SeenInv base z.2.2.1 := by
  refine OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (stampedKnownReduction (pairKnownSeen countStamp) decode crypto) (fun st => SeenInv base st.2.1) ?_ work inv
  intro query st holds z reached
  change z ∈ support ((stack Known.compiler (stampedReduction (pairKnownSeen countStamp) decode crypto) query).run
    (st.1, st.2)) at reached
  rw [stack_apply, support_map] at reached
  obtain ⟨y, member, rfl⟩ := reached
  refine OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (stampedReduction (pairKnownSeen countStamp) decode crypto) (fun t => SeenInv base t.1) ?_
    ((Known.compiler query).run st.1) holds y member
  intro dynamic before good result stepped
  simp only [stampedReduction, StateT.run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at stepped
  obtain ⟨_, _, rfl⟩ := stepped
  exact seen_step base dynamic before.1 good

end Bridge

-- dependency guards
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.clientView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.clientView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.wordProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.wordProjection
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.piI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.piI
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.TauI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.TauI
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.badT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.badT
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.badT_decidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.badT_decidable
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.bad_factors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.bad_factors
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.flat_absorb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.flat_absorb
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.flat_bit_ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.flat_bit_ordinary
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.flat_bit_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.flat_bit_read
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.flat_step_ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.flat_step_ordinary
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.flat_step_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.flat_step_read
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.liftLower' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.liftLower
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.count_classes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.count_classes
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.count_class' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.count_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.paired_counted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.paired_counted
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.stack_lower' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.stack_lower
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.known_paired' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.known_paired
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.word_paired' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.word_paired
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.SeenInv' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.SeenInv
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.seen_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.seen_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.seen_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.seen_run

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject
