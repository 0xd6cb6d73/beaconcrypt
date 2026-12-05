-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge

/-! Word-level congruence for the initial ideal steps. Two flattened states with the same projection run each counted Word query with the same law of the erasure step's projected outcome, by the erasure step's per-query congruence after the counter bridge. Observations that read a Word reply only through a function determined by its reply view (the view, read and KEM replies verbatim, a Build reply verbatim, the public reply of an ordinary command: the success bit of a raw receive) therefore have the same law. The second part writes an ordinary non-Finish query of the initial client as one view query and one low query and shows that its masked projected outcome depends on the low reply only through the public reply. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord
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

/-- Equal computations are equal in distribution. -/
theorem eq_dist {A : Type} {x y : ProbComp A} (equal : x = y) : x =ᵈ y := equal ▸ EvalDistEq.rfl

/-- A two-stage law agrees when the first stages agree after a projection of their state and the continuation reads that state only through the projection. -/
theorem proj_bind_congr {A L V W : Type} (π : L → V) (x y : ProbComp (A × L)) (k : A × L → ProbComp (Option W))
    (first : Prod.map id π <$> x = Prod.map id π <$> y)
    (cont : ∀ a l l', π l = π l' → k (a, l) =ᵈ k (a, l')) : x >>= k =ᵈ y >>= k := by
  classical
  let next : A × V → ProbComp (Option W) := fun observed =>
    if found : ∃ l, π l = observed.2 then k (observed.1, found.choose) else pure none
  have reduce : ∀ z : ProbComp (A × L), z >>= k =ᵈ (Prod.map id π <$> z) >>= next := by
    intro z
    rw [bind_map_left]
    refine EvalDistEq.bind_right z fun p => ?_
    have found : ∃ l, π l = π p.2 := ⟨p.2, rfl⟩
    simp only [Prod.map, id_eq, found, _root_.dite_true]
    exact cont p.1 p.2 found.choose found.choose_spec.symm
  refine (reduce x).trans ?_
  rw [first]
  exact (reduce y).symm

/-- The flagged-free paired projection of the erasure step agrees whenever the Word part of the projection agrees. -/
theorem paired_same {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (w w' : State n source P KemSK) (next next' : Nat) (rs rs' : RandomState) (c c' : Counts)
    (same : wordProjection (w, (next, (rs, c))) = wordProjection (w', (next', (rs', c')))) :
    stampedStateProjection payloadKeep .serverToBeacon 0 (w, (next, ((c, false), rs))) =
      stampedStateProjection payloadKeep .serverToBeacon 0 (w', (next', ((c', false), rs'))) := by
  simp only [wordProjection, stampedStateProjection, Prod.mk.injEq] at same ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := same
  exact ⟨h1, h2, by simp [h3], h4, h5⟩

/-- Whether a raw-receive reply view reports an opened record. -/
def openSome {Kept : Type} : (arguments : Option (RawCtxInterpretedArguments.Input RawCtxSelectedMessageKey.Slot
    RawCtxWholeOwner.OpenContext)) → RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RecordOpenResultAt Kept arguments → Bool
  | none, reply => reply.isSome
  | some _, reply => reply.isSome

/-- The raw-receive reply view keeps exactly whether a record was opened. -/
theorem open_some {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (arguments : Option (RawCtxInterpretedArguments.Input RawCtxSelectedMessageKey.Slot RawCtxWholeOwner.OpenContext))
    (reply : Option RawCtxWholeOwner.Decrypted) :
    openSome arguments (RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordOpenReplyViewAt keep arguments reply) =
      PqxdhDeploymentInterface.succeeded reply := by
  cases arguments <;> cases reply <;> rfl

/-- The public reply of an ordinary query, read off the erasure step's reply view. -/
noncomputable def decodeP {source : RegistrationNativeMldsa.Source} {KemSK : Type} (parsed : Nat) :
    (query : OrdinarySpec.Domain) →
    FixedVReply (source := source) (KemSK := KemSK) (Nat × Pqxdh.Bytes) (.low parsed (.inl query)) →
      OrdinarySpec.Range query
  | .inl _, σ => σ.2.1
  | .inr (.create _ _ _), σ => σ.2.1
  | .inr (.bundle _), σ => σ.2.1
  | .inr (.accept _), σ => σ.2.1
  | .inr (.build _ _), σ => σ.2.1
  | .inr (.finish _ _), σ => σ.2.1.isSome
  | .inr (.hmac _ _), σ => σ.2.1
  | .inr (.hash _), σ => σ.2.1
  | .inr (.serverSend _ _), σ => σ.2.1
  | .inr (.serverRaw _), σ => openSome σ.1 σ.2.1
  | .inr (.beaconSend _ _), σ => σ.2.1
  | .inr (.beaconRaw _ _), σ => openSome σ.1 σ.2.1

/-- The root table after an ordinary query, from its public reply: a Build records the consumed token's root, every other non-Finish query keeps the table. -/
noncomputable def rootsOf : (query : OrdinarySpec.Domain) → OrdinarySpec.Range query → (Nat → Option CellService.Handle) →
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Roots CellService.Handle →
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Roots CellService.Handle
  | .inr (.build handle _), reply, tokens, before =>
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build handle reply (tokens handle) before
  | _, _, _, before => before

/-- The client state reached by an ordinary query. -/
noncomputable def ordClient {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    (g : StateGI CellService.Handle source KemSK) (query : OrdinarySpec.Domain) (view : View CellService.Handle)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range (.inl query))
    (obs : List (Option CellService.Handle)) : StateGI CellService.Handle source KemSK :=
  { g with
    core := afterLowG last none (.inl query) reply obs view g.core
    sourceOrdinal := g.sourceOrdinal + 1
    transcript := g.transcript ++ [Entry.mk (.inl query) (project query reply)]
    application := g.application ++ applicationReply query reply }

/-- Ordinary queries other than Finish. -/
def ordinaryNonFinish : OrdinarySpec.Domain → Prop
  | .inr (.finish _ _) => False
  | _ => True


section Word
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : Session budget) (world : CellService.World)


/-- The erasure step's projected outcome of one Word query from the entering Word state `before`. -/
noncomputable def viewOf (query : VQuery) (before : State n source P KemSK) :=
  Prod.map (fixedVResultView payloadKeep cfg.setup.source world .serverToBeacon 0 cfg.route
    (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before query)
    (Prod.map (id (α := Nat)) (Prod.map (id (α := Counts × Bool))
      (Prod.map (id (α := AdaptiveCtxDynamicKnownKeys.ReductionState)) (receiveView payloadKeep))))

/-- Any observation of a counted Word query that factors through the erasure step's projected outcome has the same law from two states with the same Word projection. -/
theorem word_view_congr (query : VQuery) (w w' : State n source P KemSK) (next next' : Nat) (rs rs' : RandomState)
    (c c' : Counts) (same : wordProjection (w, (next, (rs, c))) = wordProjection (w', (next', (rs', c'))))
    {Y : Type}
    (F : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query ×
      (State n source P KemSK × (Nat × (RandomState × Counts))) → Y)
    (H : (FixedVReply (source := source) (KemSK := KemSK) (Nat × Pqxdh.Bytes) query × SlotViewType n source P KemSK) ×
      (Nat × ((Counts × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReplayView (Nat × Pqxdh.Bytes)))) → Y)
    (factor : ∀ (before : State n source P KemSK) z,
      F (z.1.1, (z.1.2, (z.2.1, liftLower z.2.2))) = H (viewOf cfg world query before z)) :
    F <$> (wordC cfg rootIndex target world query).run (w, (next, (rs, c))) =
      F <$> (wordC cfg rootIndex target world query).run (w', (next', (rs', c'))) := by
  have law := RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.per_query_congr_stamped payloadKeep
    (pairKnownSeen countStamp) (pairKnownSeen_class countStamp count_class) cfg rootIndex target .serverToBeacon 0
    (RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_fits .serverToBeacon 0) ctxDecode
    cfg.setup.source.crypto world (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom .serverToBeacon 0)
    query w w' next next' ((c, false), rs) ((c', false), rs') (paired_same w w' next next' rs rs' c c' same)
  have mapped := congrArg (Functor.map H) law
  rw [show ((w, (next, (rs, c))) : State n source P KemSK × (Nat × (RandomState × Counts))) =
      (w, (next, liftLower ((c, false), rs))) from rfl,
    show ((w', (next', (rs', c'))) : State n source P KemSK × (Nat × (RandomState × Counts))) =
      (w', (next', liftLower ((c', false), rs'))) from rfl,
    word_paired, word_paired, Functor.map_map, Functor.map_map]
  rw [Functor.map_map, Functor.map_map] at mapped
  have left : (fun z => F (z.1.1, (z.1.2, (z.2.1, liftLower z.2.2)))) = fun z => H (viewOf cfg world query w z) :=
    funext fun z => factor w z
  have right : (fun z => F (z.1.1, (z.1.2, (z.2.1, liftLower z.2.2)))) = fun z => H (viewOf cfg world query w' z) :=
    funext fun z => factor w' z
  conv_lhs => rw [left]
  conv_rhs => rw [right]
  exact mapped

/-- A Word query whose projected reply is the reply itself: any observation of the reply and the Word projection has the same law. -/
theorem verbatim_congr (query : VQuery)
    (verbatim : ∀ (before : State n source P KemSK) r (w' : State n source P KemSK),
      (fixedVResultView payloadKeep cfg.setup.source world .serverToBeacon 0 cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before query (r, w')).2 = slotView .serverToBeacon 0 w')
    {Y : Type} (reply : (FixedVReply (source := source) (KemSK := KemSK) (Nat × Pqxdh.Bytes) query) →
      (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query)
    (exact : ∀ (before : State n source P KemSK) r (w' : State n source P KemSK),
      reply (fixedVResultView payloadKeep cfg.setup.source world .serverToBeacon 0 cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before query (r, w')).1 = r)
    (G : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query →
      RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ViewType (wordProjection (n := n) (source := source) (P := P) (KemSK := KemSK)) → Y)
    (w w' : State n source P KemSK) (next next' : Nat) (rs rs' : RandomState) (c c' : Counts)
    (same : wordProjection (w, (next, (rs, c))) = wordProjection (w', (next', (rs', c')))) :
    (fun p => G p.1 (wordProjection p.2)) <$> (wordC cfg rootIndex target world query).run (w, (next, (rs, c))) =
      (fun p => G p.1 (wordProjection p.2)) <$> (wordC cfg rootIndex target world query).run (w', (next', (rs', c'))) := by
  refine word_view_congr cfg rootIndex target world query w w' next next' rs rs' c c' same _
    (fun z => G (reply z.1.1) (z.1.2, z.2.1, z.2.2.1.1, z.2.2.2.1, z.2.2.2.2)) ?_
  rintro before ⟨⟨r, w2⟩, n2, ⟨c2, b2⟩, red2, recv2⟩
  dsimp only [viewOf, Prod.map, id]
  rw [exact before r w2, verbatim before r w2]
  rfl

/-- A Word query whose reply view determines a function `proj` of the reply: any observation of `proj` and the Word projection has the same law. -/
theorem decoded_congr (query : VQuery) {R Y : Type}
    (dec : FixedVReply (source := source) (KemSK := KemSK) (Nat × Pqxdh.Bytes) query → R)
    (proj : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query → R)
    (verbatim : ∀ (before : State n source P KemSK) r (w' : State n source P KemSK),
      (fixedVResultView payloadKeep cfg.setup.source world .serverToBeacon 0 cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before query (r, w')).2 = slotView .serverToBeacon 0 w')
    (exact : ∀ (before : State n source P KemSK) r (w' : State n source P KemSK),
      dec (fixedVResultView payloadKeep cfg.setup.source world .serverToBeacon 0 cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before query (r, w')).1 = proj r)
    (G : R → RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ViewType (wordProjection (n := n) (source := source) (P := P) (KemSK := KemSK)) → Y)
    (w w' : State n source P KemSK) (next next' : Nat) (rs rs' : RandomState) (c c' : Counts)
    (same : wordProjection (w, (next, (rs, c))) = wordProjection (w', (next', (rs', c')))) :
    (fun p => G (proj p.1) (wordProjection p.2)) <$> (wordC cfg rootIndex target world query).run (w, (next, (rs, c))) =
      (fun p => G (proj p.1) (wordProjection p.2)) <$> (wordC cfg rootIndex target world query).run (w', (next', (rs', c'))) := by
  refine word_view_congr cfg rootIndex target world query w w' next next' rs rs' c c' same _
    (fun z => G (dec z.1.1) (z.1.2, z.2.1, z.2.2.1.1, z.2.2.2.1, z.2.2.2.2)) ?_
  rintro before ⟨⟨r, w2⟩, n2, ⟨c2, b2⟩, red2, recv2⟩
  dsimp only [viewOf, Prod.map, id]
  rw [exact before r w2, verbatim before r w2]
  rfl

/-- The erasure step's reply view of an ordinary non-Finish query determines its public reply and keeps its observations. -/
theorem decode_view (parsed : Nat) (query : OrdinarySpec.Domain) (notFinish : ordinaryNonFinish query)
    (before : State n source P KemSK)
    (r : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range (.low parsed (.inl query)))
    (w' : State n source P KemSK) :
    decodeP parsed query (fixedVResultView payloadKeep cfg.setup.source world .serverToBeacon 0 cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before (.low parsed (.inl query)) (r, w')).1 = project query r.1 ∧
    (fixedVResultView payloadKeep cfg.setup.source world .serverToBeacon 0 cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before (.low parsed (.inl query)) (r, w')).1.2.2 = r.2 ∧
    (fixedVResultView payloadKeep cfg.setup.source world .serverToBeacon 0 cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before (.low parsed (.inl query)) (r, w')).2 =
      slotView .serverToBeacon 0 w' := by
  rcases query with coin | ⟨_, _, _⟩ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | ⟨_, _⟩ | ⟨_, _⟩
  all_goals try (refine ⟨?_, ?_, ?_⟩ <;> rfl)
  · exact notFinish.elim
  · exact ⟨open_some payloadKeep _ r.1, rfl, rfl⟩
  · exact ⟨open_some payloadKeep _ r.1, rfl, rfl⟩

/-- An ordinary query is one view query followed by one low query. -/
theorem ordinary_run (bit : Bool) (query : OrdinarySpec.Domain) (g : StateGI CellService.Handle source KemSK)
    (l : State n source P KemSK × (Nat × (RandomState × Counts))) (e : Bool) :
    (initialFlat cfg rootIndex target world bit (.inl (.inl query))).run ((g, l), e) =
      (do
        let a ← (wordC cfg rootIndex target world .view).run l
        let r ← (wordC cfg rootIndex target world (.low a.1.parsed (.inl query))).run a.2
        pure (project query r.1.1, ((ordClient g query a.1 r.1.1 r.1.2, r.2),
          e || escapeI (.inl (.inl query)) (g, l) (ordClient g query a.1 r.1.1 r.1.2, r.2)))) := by
  have unfolded : (initialG last (some target.2.val) bit (.inl (.inl query))).run g =
      (do
        let view ← (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).query .view
        let result ← (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).query
          (.low view.parsed (.inl query))
        pure (project query result.1, ordClient g query view result.1 result.2)) := by
    simp only [initialG, StateT.run, lowG, bind_assoc, pure_bind]
    rfl
  change (fun result => (result.1, (result.2, e || escapeI (.inl (.inl query)) (g, l) result.2))) <$>
    (stack (initialG last (some target.2.val) bit) (wordC cfg rootIndex target world) (.inl (.inl query))).run (g, l) = _
  rw [stack_apply, unfolded]
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_spec_query, StateT.run_bind, StateT.run_pure, map_bind, map_pure]

omit primitive in
/-- An ordinary query never raises the escape receipt. -/
theorem ordinary_quiet (query : OrdinarySpec.Domain)
    (before after : RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.FlatCore n source P KemSK) :
    escapeI (.inl (.inl query)) before after = false := by
  simp [escapeI, RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeStep,
    RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.triggerI]

/-- The masked projected outcome of an ordinary non-Finish query from its public reply and reached Word projection. -/
noncomputable def ordOut (g : StateGI CellService.Handle source KemSK) (e : Bool) (query : OrdinarySpec.Domain)
    (view : View CellService.Handle) (reply : OrdinarySpec.Range query)
    (wp : RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ViewType (wordProjection (n := n) (source := source) (P := P) (KemSK := KemSK))) :
    Option (OrdinarySpec.Range query × TauI n source P KemSK) :=
  maskOut badT (reply, ((⟨g.core.ledger, rootsOf query reply view.tokens g.core.roots, g.core.snapshots,
      RegistrationNativePlatformPublicAdapterLiveDisclosure.tick g.core.history, g.core.flag⟩,
    g.selected, g.transcript ++ [Entry.mk (.inl query) reply],
    g.application.map (fun entry => (entry.1, entry.2.map List.length)), g.sourceOrdinal + 1), wp, e))

omit primitive in
/-- The masked projected outcome of an ordinary non-Finish query factors through its public reply. -/
theorem ord_out (g : StateGI CellService.Handle source KemSK) (e : Bool) (query : OrdinarySpec.Domain)
    (notFinish : ordinaryNonFinish query) (view : View CellService.Handle)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range (.inl query)) (obs : List (Option CellService.Handle))
    (l2 : State n source P KemSK × (Nat × (RandomState × Counts))) :
    maskOut badT (Prod.map id piI (project query reply, ((ordClient g query view reply obs, l2), e))) =
      ordOut g e query view (project query reply) (wordProjection l2) := by
  rcases query with coin | ⟨_, _, _⟩ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | ⟨_, _⟩ | ⟨_, _⟩
  all_goals first
    | exact notFinish.elim
    | simp [ordClient, ordOut, piI, clientView, afterLowG, RegistrationNativePlatformPublicAdapterLiveFsHandleClient.updateG,
        rootsOf, applicationReply, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note, project]

/-- The masked projected law of an ordinary non-Finish query, through its public reply. -/
theorem ordinary_masked (bit : Bool) (query : OrdinarySpec.Domain) (notFinish : ordinaryNonFinish query)
    (g : StateGI CellService.Handle source KemSK) (l : State n source P KemSK × (Nat × (RandomState × Counts))) (e : Bool) :
    maskOut badT <$> Prod.map id piI <$> (initialFlat cfg rootIndex target world bit (.inl (.inl query))).run ((g, l), e) =
      (wordC cfg rootIndex target world .view).run l >>= fun a =>
        (fun r => ordOut g e query a.1 (project query r.1.1) (wordProjection r.2)) <$>
          (wordC cfg rootIndex target world (.low a.1.parsed (.inl query))).run a.2 := by
  rw [ordinary_run]
  simp only [map_bind, map_pure, ordinary_quiet, Bool.or_false]
  refine bind_congr fun a => ?_
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  exact congrArg pure (ord_out g e query notFinish a.1 r.1.1 r.1.2 r.2)

end Word

-- dependency guards
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.eq_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.eq_dist
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.proj_bind_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.proj_bind_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.paired_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.paired_same
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.openSome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.openSome
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.open_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.open_some
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.decodeP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.decodeP
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.rootsOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.rootsOf
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.ordClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.ordClient
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.ordinaryNonFinish' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.ordinaryNonFinish
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.viewOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.viewOf
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.word_view_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.word_view_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.verbatim_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.verbatim_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.decoded_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.decoded_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.decode_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.decode_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.ordinary_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.ordinary_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.ordinary_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.ordinary_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.ordOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.ordOut
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.ord_out' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.ord_out
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.ordinary_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.ordinary_masked

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord
