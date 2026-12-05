-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject

/-! The challenge step of the flattened initial ideal run. A refused challenge only appends a public transcript entry and ticks the history, without reading the hidden bit. An admitted challenge (nothing selected before, admissible lengths) asks the Word for its public view and then runs one Build of the selected payload at the first Server-to-Beacon cell. The erasure step's initial Build law compares the two payloads from the same Word state: the complete projected result agrees once every result that issued a known-key seal is masked. Every masked result also raises the escape receipt here, because the known-seal counter grew during the admitted challenge, so the masked projected laws of both bits agree. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec VQuery View afterLowG)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts countStamp escapeHandler)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (wordWith)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (StateGI initialG)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore (FlatCore FlatStateI initialFlat innerI upperWith escapeI)
open RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute (ctxDecode)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Admissible challengeEntry)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)
open RegistrationNativePlatformPublicAdapterLiveFsIdealErasure (stampedKnownReduction pairKnownSeen payloadKeep
  maskStampedOutcome receiveView ReplayView slotView SlotViewType)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject (clientView piI TauI badT)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject (liftLower count_class word_paired SeenInv seen_run)

local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec

/-- The client state reached by an admitted challenge, from the Word's view, Build reply and observations. -/
noncomputable def challengeClient {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    (g : StateGI CellService.Handle source KemSK) (session : Nat) (left right : Slice U8)
    (view : View CellService.Handle) (reply : Option PqxdhServerRegistrationPublication.Response)
    (obs : List (Option CellService.Handle)) : StateGI CellService.Handle source KemSK :=
  { g with
    core := afterLowG last none (.inl (.inr (.build session none))) reply obs view g.core
    selected := some ⟨session, left, right, view, g.core.roots, g.transcript, g.core.history.position, g.sourceOrdinal⟩
    sourceOrdinal := g.sourceOrdinal + 1
    transcript := g.transcript ++ [challengeEntry session left right reply] }

/-- Two binds agree in distribution when their continuations agree at every supported first result. -/
theorem bind_congr_support {A B : Type} (x : ProbComp A) (f g : A → ProbComp B)
    (agree : ∀ a ∈ support x, f a =ᵈ g a) : x >>= f =ᵈ x >>= g := by
  let _ : MeasurableSpace B := ⊤
  exact EvalDistEq.of_evalDist_eq
    (OracleComp.evalDist_bind_congr_of_support x f g fun a member => (agree a member).evalDist_eq)

/-- Two maps agree when their functions agree on the support. -/
theorem map_congr_support {A B : Type} (x : ProbComp A) (f g : A → B) (agree : ∀ a ∈ support x, f a = g a) :
    f <$> x = g <$> x := by
  simp only [map_eq_bind_pure_comp]
  exact bind_congr_of_forall_mem_support x fun a member => by rw [Function.comp_apply, Function.comp_apply, agree a member]

/-- A law that agrees after a common observation `M` transfers to two observations that factor through `M` on their supports. -/
theorem observe_transfer {Z Y W : Type} (x y : ProbComp Z) (F G : Z → W) (M : Z → Y) (Ψ : Y → W)
    (left : ∀ z ∈ support x, F z = Ψ (M z)) (right : ∀ z ∈ support y, G z = Ψ (M z)) (law : M <$> x =ᵈ M <$> y) :
    F <$> x =ᵈ G <$> y := by
  rw [map_congr_support x F (Ψ ∘ M) left, map_congr_support y G (Ψ ∘ M) right]
  have mapped := law.map Ψ
  rwa [Functor.map_map, Functor.map_map] at mapped

section Run
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : Session budget) (world : CellService.World)

/-- The counted Word of the flattened initial run. -/
noncomputable abbrev wordC :=
  wordWith cfg rootIndex target world (stopFrom .serverToBeacon 0) .serverToBeacon 0 (countedCtx ctxDecode cfg.setup.source.crypto)

/-- An admitted challenge is one view query followed by one Build query of the selected payload. -/
theorem challenge_run (bit : Bool) (session : Nat) (left right : Slice U8) (g : StateGI CellService.Handle source KemSK)
    (l : State n source P KemSK × (Nat × (RandomState × Counts))) (e : Bool)
    (fresh : g.selected = none) (admissible : Admissible left right) :
    (initialFlat cfg rootIndex target world bit (.inl (.inr (.build session left right)))).run ((g, l), e) =
      (do
        let a ← (wordC cfg rootIndex target world .view).run l
        let r ← (wordC cfg rootIndex target world
          (.low a.1.parsed (.inl (.inr (.build session (some (if bit then right else left))))))).run a.2
        pure (r.1.1, ((challengeClient g session left right a.1 r.1.1 r.1.2, r.2),
          e || escapeI (.inl (.inr (.build session left right))) (g, l) (challengeClient g session left right a.1 r.1.1 r.1.2, r.2)))) := by
  have condition : ((!g.selected.isSome) = true ∧ Admissible left right) := ⟨by simp [fresh], admissible⟩
  change (fun result => (result.1, (result.2, e || escapeI (.inl (.inr (.build session left right))) (g, l) result.2))) <$>
    (stack (initialG last (some target.2.val) bit) (wordC cfg rootIndex target world)
      (.inl (.inr (.build session left right)))).run (g, l) = _
  have unfolded : (initialG last (some target.2.val) bit (.inl (.inr (.build session left right)))).run g =
      (do
        let view ← (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).query .view
        let result ← (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).query
          (.low view.parsed (.inl (.inr (.build session (some (if bit then right else left))))))
        pure (result.1, challengeClient g session left right view result.1 result.2)) := by
    simp only [initialG, StateT.run]
    rw [ite_eq_left_of_eq_true _ _ (eq_true condition)]
    simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.lowViewG, bind_assoc, pure_bind]
    rfl
  rw [stack_apply, unfolded]
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_spec_query, StateT.run_bind, StateT.run_pure, map_bind, map_pure]

/-- A refused challenge reads neither the hidden bit nor the Word. -/
theorem challenge_refused (session : Nat) (left right : Slice U8) (s : FlatStateI n source P KemSK)
    (refused : ¬ ((!s.1.1.selected.isSome) = true ∧ Admissible left right)) :
    (initialFlat cfg rootIndex target world false (.inl (.inr (.build session left right)))).run s =
      (initialFlat cfg rootIndex target world true (.inl (.inr (.build session left right)))).run s := by
  obtain ⟨⟨g, l⟩, e⟩ := s
  change (fun result => (result.1, (result.2, e || escapeI (.inl (.inr (.build session left right))) (g, l) result.2))) <$>
    (stack (initialG last (some target.2.val) false) (wordC cfg rootIndex target world)
      (.inl (.inr (.build session left right)))).run (g, l) =
    (fun result => (result.1, (result.2, e || escapeI (.inl (.inr (.build session left right))) (g, l) result.2))) <$>
    (stack (initialG last (some target.2.val) true) (wordC cfg rootIndex target world)
      (.inl (.inr (.build session left right)))).run (g, l)
  rw [stack_apply, stack_apply]
  simp only [initialG, StateT.run]
  rw [ite_eq_right_of_eq_false _ _ (eq_false refused), ite_eq_right_of_eq_false _ _ (eq_false refused)]

/-- The masked projected outcome of an admitted challenge, computed from the erasure step's masked Build outcome. -/
noncomputable def challengeView (g : StateGI CellService.Handle source KemSK)
    (l : State n source P KemSK × (Nat × (RandomState × Counts))) (e : Bool) (session : Nat) (left right : Slice U8)
    (view : View CellService.Handle) :
    Option (((Option PqxdhServerRegistrationPublication.Response × List (Option CellService.Handle)) × SlotViewType n source P KemSK) ×
      (Nat × ((Counts × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReplayView (Nat × Pqxdh.Bytes))))) →
    Option (Option PqxdhServerRegistrationPublication.Response × TauI n source P KemSK)
  | none => none
  | some ((reply, viewed), (next, ((counts, _), (reduction, replay)))) =>
      maskOut badT (reply.1, (clientView (challengeClient g session left right view reply.1 reply.2),
        (viewed, next, counts, reduction, replay),
        e || (RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.firstI (g, l) &&
          RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.triggerI (.inl (.inr (.build session left right))) (g, l) &&
          (decide (l.2.2.2.2 < counts.2) ||
            (decide (RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.producedI (g, l) <
              viewed.1.1.1.world.world.produced.length) && decide (counts.1 = l.2.2.2.1))))))

/-- Challenge step premise: from any unflagged state both bits give the same masked projected one-query law. -/
theorem flat_step_challenge (session : Nat) (left right : Slice U8) (s : FlatStateI n source P KemSK)
    (_good : ¬ badT (piI s)) :
    maskOut badT <$> Prod.map id piI <$>
        (initialFlat cfg rootIndex target world false (.inl (.inr (.build session left right)))).run s =ᵈ
      maskOut badT <$> Prod.map id piI <$>
        (initialFlat cfg rootIndex target world true (.inl (.inr (.build session left right)))).run s := by
  obtain ⟨⟨g, l⟩, e⟩ := s
  by_cases admitted : (!g.selected.isSome) = true ∧ Admissible left right
  swap
  · rw [challenge_refused cfg rootIndex target world session left right ((g, l), e) admitted]
  obtain ⟨freshBit, admissible⟩ := admitted
  have fresh : g.selected = none := by cases h : g.selected <;> simp_all
  obtain ⟨w, next, rs, cnt⟩ := l
  rw [challenge_run cfg rootIndex target world false session left right g _ e fresh admissible,
    challenge_run cfg rootIndex target world true session left right g _ e fresh admissible]
  simp only [map_bind, map_pure]
  apply bind_congr_support
  rintro ⟨v, w1, next1, rs1, cnt1⟩ viewed
  have before : cnt.2 ≤ cnt1.2 := by
    rw [show ((w, (next, (rs, cnt))) : State n source P KemSK × (Nat × (RandomState × Counts))) =
      (w, (next, liftLower ((cnt, false), rs))) from rfl, word_paired, support_map] at viewed
    obtain ⟨z, member, same⟩ := viewed
    have inv := seen_run ctxDecode cfg.setup.source.crypto cnt.2 _ next ((cnt, false), rs)
      ⟨le_refl _, fun raised => absurd raised (by simp)⟩ z member
    have counters : z.2.2.1.1 = cnt1 := congrArg (fun x => x.2.2.2.2) same
    rw [← counters]
    exact inv.1
  rw [show ((w1, (next1, (rs1, cnt1))) : State n source P KemSK × (Nat × (RandomState × Counts))) =
    (w1, (next1, liftLower ((cnt1, false), rs1))) from rfl, word_paired, word_paired]
  simp only [bind_pure_comp, Functor.map_map]
  have agree := RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payloadKeep_agree_of_length
    (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right) admissible.1
  have law := RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_build_step_stamped payloadKeep countStamp
    count_class cfg rootIndex v.parsed target ctxDecode cfg.setup.source.crypto world (stopFrom .serverToBeacon 0)
    (RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_fits .serverToBeacon 0) session left right agree
    w1 w1 next1 next1 cnt1 cnt1 rs1 rs1 rfl
  rw [Functor.map_map, Functor.map_map] at law
  refine observe_transfer _ _ _ _ _ (challengeView g (w, (next, (rs, cnt))) e session left right v) ?_ ?_ law
  all_goals
    rintro ⟨⟨reply, after⟩, nextAfter, ⟨countsAfter, seen⟩, rsAfter⟩ member
    have inv := seen_run ctxDecode cfg.setup.source.crypto cnt1.2 _ next1 ((cnt1, false), rs1)
      ⟨le_refl _, fun raised => absurd raised (by simp)⟩ _ member
    cases seen
    · rfl
    · have grew : cnt.2 < countsAfter.2 := Nat.lt_of_le_of_lt before (inv.2 rfl)
      change _ = none
      simp [maskOut, badT, piI, escapeI, RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeStep,
        RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.firstI,
        RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.triggerI, fresh, admissible, liftLower, grew]

/-- A read is one Word read query followed by the client's read continuation. -/
theorem read_run (bit : Bool) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (g : StateGI CellService.Handle source KemSK) (l : State n source P KemSK × (Nat × (RandomState × Counts))) (e : Bool) :
    (initialFlat cfg rootIndex target world bit (.inr request)).run ((g, l), e) =
      (do
        let a ← (wordC cfg rootIndex target world
          (.read (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix g.transcript) request)).run l
        let res ← (simulateQ (wordC cfg rootIndex target world)
          (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK (some target.2.val) request g.core a.1)).run a.2
        pure (res.1.1, (({ g with core := res.1.2 }, res.2),
          e || escapeI (.inr request) (g, l) ({ g with core := res.1.2 }, res.2)))) := by
  change (fun result => (result.1, (result.2, e || escapeI (.inr request) (g, l) result.2))) <$>
    (stack (initialG last (some target.2.val) bit) (wordC cfg rootIndex target world) (.inr request)).run (g, l) = _
  have unfolded : (initialG last (some target.2.val) bit (.inr request)).run g =
      (do
        let reply ← (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).query
          (.read (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix g.transcript) request)
        let res ← RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK (some target.2.val) request g.core reply
        pure (res.1, { g with core := res.2 })) := by
    simp only [initialG, StateT.run, RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT]
    exact bind_assoc _ _ _
  rw [stack_apply, unfolded]
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_spec_query, StateT.run_bind, StateT.run_pure, map_bind, map_pure]

/-- Every demand for withheld material is answered `stopped` (or `policy`) by the Word, and the client then raises its stop flag: an unflagged read result comes from a non-stopped, non-policy Word read reply. -/
theorem slot_demand_flag (bit : Bool) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (s : FlatStateI n source P KemSK) :
    ∀ r ∈ support ((initialFlat cfg rootIndex target world bit (.inr request)).run s), r.2.1.1.core.flag = false →
      ∃ reply : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK, ∃ lower,
        (reply, lower) ∈ support ((wordC cfg rootIndex target world
          (.read (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix s.1.1.transcript) request)).run s.1.2) ∧
        reply ≠ .stopped ∧ reply ≠ .policy := by
  obtain ⟨⟨g, l⟩, e⟩ := s
  intro r reached unflagged
  rw [read_run, mem_support_bind_iff] at reached
  obtain ⟨⟨reply, lower⟩, answered, rest⟩ := reached
  refine ⟨reply, lower, answered, ?_, ?_⟩ <;> rintro rfl <;>
    simp [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK] at rest <;>
    (obtain ⟨_, rfl⟩ := rest) <;> simp at unflagged

end Run

-- dependency guards
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.challengeClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.challengeClient
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.bind_congr_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.bind_congr_support
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.map_congr_support' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.map_congr_support
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.observe_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.observe_transfer
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.wordC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.wordC
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.challenge_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.challenge_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.challenge_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.challenge_refused
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.challengeView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.challengeView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.flat_step_challenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.flat_step_challenge
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.read_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.read_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.slot_demand_flag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.slot_demand_flag

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge
