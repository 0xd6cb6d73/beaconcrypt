-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord

/-! Congruence of the flattened initial handler under the projection, for every query other than Finish. A read, a challenge (refused or admitted) and an ordinary command are each a short chain of Word queries. Two states with the same projection give the same law for the first query's reply and Word projection, and the remaining chain reads the earlier state only through that projection, so the masked projected one-query laws agree. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec VQuery View)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts countStamp)
open RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute (ctxDecode)
open RegistrationNativePlatformPublicAdapterLiveFsIdealErasure (stampedStateProjection payloadKeep pairKnownSeen
  pairKnownSeen_class receiveView ReplayView slotView SlotViewType FixedVReply fixedVResultView)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject (wordProjection liftLower count_class word_paired)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge (wordC read_run challenge_run challengeClient)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (initialG)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Admissible challengeEntry OrdinarySpec project Entry)
open RegistrationNativePlatformPublicAdapterInitialPayloadRuntime (applicationReply)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (afterLowG lowG)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject (piI badT clientView TauI)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore (FlatStateI initialFlat escapeI)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (StateGI)

open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord

section Word
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : Session budget) (world : CellService.World)

/-- The read continuation after the Word read reply has the same projected law from two states with the same Word projection. -/
theorem read_cont_congr (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (core : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    {Y : Type} (Q : (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) ×
      RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK) →
      RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ViewType (wordProjection (n := n) (source := source) (P := P) (KemSK := KemSK)) → Option Y)
    (reply : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK)
    (l l' : State n source P KemSK × (Nat × (RandomState × Counts))) (same : wordProjection l = wordProjection l') :
    ((simulateQ (wordC cfg rootIndex target world)
        (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK refused request core reply)).run l >>=
      fun res => pure (Q res.1 (wordProjection res.2))) =ᵈ
    ((simulateQ (wordC cfg rootIndex target world)
        (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK refused request core reply)).run l' >>=
      fun res => pure (Q res.1 (wordProjection res.2))) := by
  obtain ⟨w, next, rs, c⟩ := l
  obtain ⟨w', next', rs', c'⟩ := l'
  cases reply with
  | policy => simp [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, same]
  | stopped => simp [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, same]
  | value secret => simp [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, same]
  | kem handle =>
    cases handle with
    | none => simp [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, same]
    | some handle =>
      by_cases blocked : refused = some handle
      · simp [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, blocked, same]
      · simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, blocked, ↓reduceIte]
        have law := verbatim_congr cfg rootIndex target world (.kem handle) (fun _ _ _ => rfl) (fun σ => σ.2)
          (fun _ _ _ => rfl)
          (fun r wp => Q (Option.map RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret.kem r,
            { core with history := (RegistrationNativePlatformPublicAdapterLiveDisclosure.note request
              (Option.map RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret.kem r) core.history) }) wp)
          w w' next next' rs rs' c c' same
        have inner : ∀ l0 : State n source P KemSK × (Nat × (RandomState × Counts)),
            (simulateQ (wordC cfg rootIndex target world)
              (Option.map (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret.kem :
              KemSK → RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) <$>
                (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).query (.kem handle))).run l0 =
            (fun p => (Option.map (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret.kem :
              KemSK → RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) p.1, p.2)) <$>
              (wordC cfg rootIndex target world (.kem handle)).run l0 := by
          intro l0
          erw [simulateQ_map, simulateQ_spec_query, StateT.run_map]
          rfl
        apply eq_dist
        simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
        erw [inner, inner]
        simp only [bind_pure_comp]
        exact law

omit primitive in
/-- Only an admitted challenge can raise the escape receipt; a read never does. -/
theorem read_quiet (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before after : RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.FlatCore n source P KemSK) :
    escapeI (.inr request) before after = false := by
  simp [escapeI, RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeStep,
    RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.triggerI]

/-- Read congruence premise: two states with the same projection give the same masked projected read law. -/
theorem read_congr (b : Bool) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (s s' : FlatStateI n source P KemSK) (same : piI s = piI s') :
    maskOut badT <$> Prod.map id piI <$> (initialFlat cfg rootIndex target world b (.inr request)).run s =ᵈ
      maskOut badT <$> Prod.map id piI <$> (initialFlat cfg rootIndex target world b (.inr request)).run s' := by
  obtain ⟨⟨g, w, next, rs, c⟩, e⟩ := s
  obtain ⟨⟨g', w', next', rs', c'⟩, e'⟩ := s'
  have hc : clientView g = clientView g' := congrArg (fun t => t.1) same
  have hw : wordProjection (w, (next, (rs, c))) = wordProjection (w', (next', (rs', c'))) :=
    congrArg (fun t => t.2.1) same
  have he : e = e' := congrArg (fun t => t.2.2) same
  have hcore : g.core = g'.core := congrArg (fun t => t.1) hc
  have htr : g.transcript = g'.transcript := congrArg (fun t => t.2.2.1) hc
  have hsel : g.selected = g'.selected := congrArg (fun t => t.2.1) hc
  have happ : g.application.map (fun entry => (entry.1, entry.2.map List.length)) =
      g'.application.map (fun entry => (entry.1, entry.2.map List.length)) := congrArg (fun t => t.2.2.2.1) hc
  have hord : g.sourceOrdinal = g'.sourceOrdinal := congrArg (fun t => t.2.2.2.2) hc
  rw [read_run, read_run]
  simp only [map_bind, map_pure, read_quiet, Bool.or_false, Prod.map, id_eq]
  dsimp only [piI]
  rw [← hcore, ← htr, ← he]
  refine EvalDistEq.trans (my := (wordC cfg rootIndex target world
    (.read (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix g.transcript) request)).run
      (w', (next', (rs', c'))) >>= _) (proj_bind_congr wordProjection _ _ _ ?_ ?_) (eq_dist ?_)
  rotate_left 2
  · congr 1
    funext a
    congr 1
    funext res
    simp only [clientView, hsel, happ, hord]
  · exact verbatim_congr cfg rootIndex target world
      (.read (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix g.transcript) request)
      (fun _ _ _ => rfl) (fun σ => σ.2) (fun _ _ _ => rfl)
      (fun r wp => (r, wp)) w w' next next' rs rs' c c' hw
  · intro reply l1 l1' h1
    exact read_cont_congr cfg rootIndex target world (some target.2.val) request g.core
      (fun x wp => maskOut badT (x.1, (clientView { g with core := x.2 }, wp, e))) reply l1 l1' h1

/-- The client state reached by a refused challenge. -/
def refusedClient (g : StateGI CellService.Handle source KemSK) (session : Nat) (left right : Slice U8) :
    StateGI CellService.Handle source KemSK :=
  { g with
    core := { g.core with history := RegistrationNativePlatformPublicAdapterLiveDisclosure.tick g.core.history }
    transcript := g.transcript ++ [challengeEntry session left right none] }

/-- A refused challenge is a pure client update. -/
theorem refused_run (bit : Bool) (session : Nat) (left right : Slice U8) (g : StateGI CellService.Handle source KemSK)
    (l : State n source P KemSK × (Nat × (RandomState × Counts))) (e : Bool)
    (refused : ¬ ((!g.selected.isSome) = true ∧ Admissible left right)) :
    (initialFlat cfg rootIndex target world bit (.inl (.inr (.build session left right)))).run ((g, l), e) =
      pure (none, ((refusedClient g session left right, l),
        e || escapeI (.inl (.inr (.build session left right))) (g, l) (refusedClient g session left right, l))) := by
  change (fun result => (result.1, (result.2, e || escapeI (.inl (.inr (.build session left right))) (g, l) result.2))) <$>
    (stack (initialG last (some target.2.val) bit) (wordC cfg rootIndex target world)
      (.inl (.inr (.build session left right)))).run (g, l) = _
  rw [stack_apply]
  simp only [initialG, StateT.run]
  rw [ite_eq_right_of_eq_false _ _ (eq_false refused)]
  rfl

omit primitive in
/-- A refused challenge never raises the escape receipt. -/
theorem refused_quiet (session : Nat) (left right : Slice U8)
    (before after : RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.FlatCore n source P KemSK)
    (refused : ¬ ((!before.1.selected.isSome) = true ∧ Admissible left right)) :
    escapeI (.inl (.inr (.build session left right))) before after = false := by
  cases marked : escapeI (.inl (.inr (.build session left right))) before after
  · rfl
  · obtain ⟨fresh, session', left', right', query, admissible⟩ :=
      RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.escapeI_admitted _ before after marked
    simp only [Sum.inl.injEq, Sum.inr.injEq,
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Challenge.build.injEq] at query
    obtain ⟨_, rfl, rfl⟩ := query
    exact absurd ⟨by simp [fresh], admissible⟩ refused

/-- The masked projected outcome of an admitted challenge, as a function of the Build reply and the reached Word projection. -/
noncomputable def admittedOut (g : StateGI CellService.Handle source KemSK)
    (l : State n source P KemSK × (Nat × (RandomState × Counts))) (e : Bool) (session : Nat) (left right : Slice U8)
    (view : View CellService.Handle)
    (reply : Option PqxdhServerRegistrationPublication.Response × List (Option CellService.Handle))
    (wp : RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ViewType (wordProjection (n := n) (source := source) (P := P) (KemSK := KemSK))) :
    Option (Option PqxdhServerRegistrationPublication.Response × TauI n source P KemSK) :=
  maskOut badT (reply.1, (clientView (challengeClient g session left right view reply.1 reply.2), wp,
    e || (RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.firstI (g, l) &&
      RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.triggerI (.inl (.inr (.build session left right))) (g, l) &&
      (decide (l.2.2.2.2 < wp.2.2.1.2) ||
        (decide (RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.producedI (g, l) <
          wp.1.1.1.1.world.world.produced.length) && decide (wp.2.2.1.1 = l.2.2.2.1))))))

/-- Challenge congruence premise: two states with the same projection give the same masked projected challenge law. -/
theorem challenge_congr (b : Bool) (session : Nat) (left right : Slice U8)
    (s s' : FlatStateI n source P KemSK) (same : piI s = piI s') :
    maskOut badT <$> Prod.map id piI <$> (initialFlat cfg rootIndex target world b (.inl (.inr (.build session left right)))).run s =ᵈ
      maskOut badT <$> Prod.map id piI <$> (initialFlat cfg rootIndex target world b (.inl (.inr (.build session left right)))).run s' := by
  obtain ⟨⟨g, w, next, rs, c⟩, e⟩ := s
  obtain ⟨⟨g', w', next', rs', c'⟩, e'⟩ := s'
  have hc : clientView g = clientView g' := congrArg (fun t => t.1) same
  have hw : wordProjection (w, (next, (rs, c))) = wordProjection (w', (next', (rs', c'))) :=
    congrArg (fun t => t.2.1) same
  have he : e = e' := congrArg (fun t => t.2.2) same
  have hcore : g.core = g'.core := congrArg (fun t => t.1) hc
  have htr : g.transcript = g'.transcript := congrArg (fun t => t.2.2.1) hc
  have hsel : g.selected = g'.selected := congrArg (fun t => t.2.1) hc
  have happ : g.application.map (fun entry => (entry.1, entry.2.map List.length)) =
      g'.application.map (fun entry => (entry.1, entry.2.map List.length)) := congrArg (fun t => t.2.2.2.1) hc
  have hord : g.sourceOrdinal = g'.sourceOrdinal := congrArg (fun t => t.2.2.2.2) hc
  have hcount : c = c' := congrArg (fun t => t.2.2.1) hw
  have hproduced : w.1.1.server.world.world.produced.length = w'.1.1.server.world.world.produced.length :=
    congrArg (fun t => t.1.1.1.1.world.world.produced.length) hw
  by_cases admitted : (!g.selected.isSome) = true ∧ Admissible left right
  · obtain ⟨freshBit, admissible⟩ := admitted
    have fresh : g.selected = none := by cases h : g.selected <;> simp_all
    have fresh' : g'.selected = none := hsel ▸ fresh
    rw [challenge_run cfg rootIndex target world b session left right g _ e fresh admissible,
      challenge_run cfg rootIndex target world b session left right g' _ e' fresh' admissible]
    simp only [map_bind, map_pure]
    refine EvalDistEq.trans (my := (wordC cfg rootIndex target world .view).run (w', (next', (rs', c'))) >>= _)
      (proj_bind_congr wordProjection _ _ _ ?_ ?_) (eq_dist ?_)
    rotate_left 2
    · congr 1
      funext a
      congr 1
      funext r
      simp only [Prod.map, piI, clientView, challengeClient, escapeI,
        RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeStep,
        RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.firstI,
        RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.triggerI,
        RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.producedI, hcore, htr, hsel, happ, hord, hcount,
        hproduced, he]
      rfl
    · exact verbatim_congr cfg rootIndex target world .view (fun _ _ _ => rfl) (fun σ => σ.2) (fun _ _ _ => rfl)
        (fun r wp => (r, wp)) w w' next next' rs rs' c c' hw
    · rintro a ⟨w1, n1, rs1, c1⟩ ⟨w1', n1', rs1', c1'⟩ h1
      simp only [bind_pure_comp]
      exact eq_dist (verbatim_congr cfg rootIndex target world
        (.low a.parsed (.inl (.inr (.build session (some (if b then right else left)))))) (fun _ _ _ => rfl)
        (fun σ => (σ.2.1, σ.2.2)) (fun _ _ _ => rfl)
        (admittedOut g (w, (next, (rs, c))) e session left right a) w1 w1' n1 n1' rs1 rs1' c1 c1' h1)
  · have refused' : ¬ ((!g'.selected.isSome) = true ∧ Admissible left right) := hsel ▸ admitted
    rw [refused_run cfg rootIndex target world b session left right g _ e admitted,
      refused_run cfg rootIndex target world b session left right g' _ e' refused',
      refused_quiet session left right _ _ admitted, refused_quiet session left right _ _ refused']
    apply eq_dist
    simp only [map_pure, Prod.map, id_eq, piI, clientView, refusedClient, Bool.or_false, hcore, htr, hsel, happ, hord, he, hw]

/-- Ordinary congruence premise for every ordinary query other than Finish. -/
theorem ordinary_congr (b : Bool) (query : OrdinarySpec.Domain) (notFinish : ordinaryNonFinish query)
    (s s' : FlatStateI n source P KemSK) (same : piI s = piI s') :
    maskOut badT <$> Prod.map id piI <$> (initialFlat cfg rootIndex target world b (.inl (.inl query))).run s =ᵈ
      maskOut badT <$> Prod.map id piI <$> (initialFlat cfg rootIndex target world b (.inl (.inl query))).run s' := by
  obtain ⟨⟨g, w, next, rs, c⟩, e⟩ := s
  obtain ⟨⟨g', w', next', rs', c'⟩, e'⟩ := s'
  have hc : clientView g = clientView g' := congrArg (fun t => t.1) same
  have hw : wordProjection (w, (next, (rs, c))) = wordProjection (w', (next', (rs', c'))) :=
    congrArg (fun t => t.2.1) same
  have he : e = e' := congrArg (fun t => t.2.2) same
  have hcore : g.core = g'.core := congrArg (fun t => t.1) hc
  have htr : g.transcript = g'.transcript := congrArg (fun t => t.2.2.1) hc
  have hsel : g.selected = g'.selected := congrArg (fun t => t.2.1) hc
  have happ : g.application.map (fun entry => (entry.1, entry.2.map List.length)) =
      g'.application.map (fun entry => (entry.1, entry.2.map List.length)) := congrArg (fun t => t.2.2.2.1) hc
  have hord : g.sourceOrdinal = g'.sourceOrdinal := congrArg (fun t => t.2.2.2.2) hc
  rw [ordinary_masked cfg rootIndex target world b query notFinish g _ e,
    ordinary_masked cfg rootIndex target world b query notFinish g' _ e']
  refine EvalDistEq.trans (my := (wordC cfg rootIndex target world .view).run (w', (next', (rs', c'))) >>= _)
    (proj_bind_congr wordProjection _ _ _ ?_ ?_) (eq_dist ?_)
  rotate_left 2
  · congr 1
    funext a
    congr 1
    funext r
    simp only [ordOut, hcore, htr, hsel, happ, hord, he]
  · exact verbatim_congr cfg rootIndex target world .view (fun _ _ _ => rfl) (fun σ => σ.2) (fun _ _ _ => rfl)
      (fun r wp => (r, wp)) w w' next next' rs rs' c c' hw
  · rintro a ⟨w1, n1, rs1, c1⟩ ⟨w1', n1', rs1', c1'⟩ h1
    exact eq_dist (decoded_congr cfg rootIndex target world (.low a.parsed (.inl query)) (decodeP a.parsed query)
      (fun r => project query r.1) (fun before r w2 => (decode_view cfg world a.parsed query notFinish before r w2).2.2)
      (fun before r w2 => (decode_view cfg world a.parsed query notFinish before r w2).1)
      (fun reply wp => ordOut g e query a reply wp) w1 w1' n1 n1' rs1 rs1' c1 c1' h1)

/-- Queries other than Finish. -/
def nonFinish : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain → Prop
  | .inl (.inl query) => ordinaryNonFinish query
  | _ => True

/-- Congruence premise of the masked projection for every query other than Finish: two states with the same projection give the same masked projected one-query law. -/
theorem flat_congr_nonfinish (b : Bool)
    (q : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (notFinish : nonFinish q) (s s' : FlatStateI n source P KemSK) (same : piI s = piI s') (_good : ¬ badT (piI s)) :
    maskOut badT <$> Prod.map id piI <$> (initialFlat cfg rootIndex target world b q).run s =ᵈ
      maskOut badT <$> Prod.map id piI <$> (initialFlat cfg rootIndex target world b q).run s' := by
  rcases q with (query | ⟨session, left, right⟩) | request
  · exact ordinary_congr cfg rootIndex target world b query notFinish s s' same
  · exact challenge_congr cfg rootIndex target world b session left right s s' same
  · exact read_congr cfg rootIndex target world b request s s' same

end Word

-- dependency guards
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.read_cont_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.read_cont_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.read_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.read_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.read_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.read_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.refusedClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.refusedClient
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.refused_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.refused_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.refused_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.refused_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.admittedOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.admittedOut
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.challenge_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.challenge_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.ordinary_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.ordinary_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.nonFinish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.nonFinish
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.flat_congr_nonfinish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.flat_congr_nonfinish

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr
