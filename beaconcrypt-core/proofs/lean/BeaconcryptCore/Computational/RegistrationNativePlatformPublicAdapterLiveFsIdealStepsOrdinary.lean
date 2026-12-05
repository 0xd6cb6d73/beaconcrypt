-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealStepsCore
/-! Ordinary commands and live reads preserve the complete masked record projection. Each proof retains the actual view/read/low prefix and its reached lower state, then applies the accepted Word law to the same continuation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG VQuery VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady (FlatState)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (AdversarySpec wordWith)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E J : Type} {base : OracleSpec J}
variable [primitive : AdapterSealPrimitive.Operations] {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : Session budget) (world : CellService.World) (stop : Direction → Nat)
variable (direction : Direction) (position : Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)


/-- Final masked observation of the same low reply, actual private-client commit and full reached Word state. -/
noncomputable def coreOut (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (view : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle)
    (client : StateG CellService.Handle source KemSK) (escape : Bool)
    (result : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range (.low view.parsed (.inl query)) ×
      (State n source P KemSK × (Nat × (RandomState × Counts)))) :=
  maskOut badR (publicProject query result.1.1,
    piR direction position ((coreClientNext query result.1.1 result.1.2 view client, result.2), escape))

/-- Matching actual fixed-reply fibers retain the same public reply, private commit, reached Word projection and mask. -/
theorem core_out_fiber (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (view : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle)
    (leftClient rightClient : StateG CellService.Handle source KemSK)
    (clients : clientView leftClient = clientView rightClient) (leftEscape rightEscape : Bool) (escapes : leftEscape = rightEscape)
    (leftWord rightWord : State n source P KemSK)
    (left right : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range (.low view.parsed (.inl query)) ×
      (State n source P KemSK × (Nat × (RandomState × Counts))))
    (same : wordResultView cfg world direction position (.low view.parsed (.inl query)) leftWord left =
      wordResultView cfg world direction position (.low view.parsed (.inl query)) rightWord right) :
    coreOut direction position query view leftClient leftEscape left = coreOut direction position query view rightClient rightEscape right := by
  have lower := congrArg Prod.snd same
  change wordProjection direction position left.2 = wordProjection direction position right.2 at lower
  have fixed := congrArg Prod.fst same
  dsimp only [wordResultView] at fixed
  have replies := congrArg (publicDecoder view.parsed query) fixed
  have observations := congrArg (fun result => result.2.2) fixed
  have leftView := public_decode_view cfg world direction position hcell view.parsed query leftWord left.1 left.2.1
  have rightView := public_decode_view cfg world direction position hcell view.parsed query rightWord right.1 right.2.1
  rw [leftView.1, rightView.1] at replies
  rw [leftView.2, rightView.2] at observations
  have client : clientView (coreClientNext query left.1.1 left.1.2 view leftClient) =
      clientView (coreClientNext query right.1.1 right.1.2 view rightClient) := by
    rw [← observations]
    exact core_client_view query left.1.1 right.1.1 replies left.1.2 view leftClient rightClient clients
  simp only [coreOut, piR, replies, client, lower, escapes]

/-- The actual public low suffix retains its complete masked result from matching kept entering states. -/
theorem core_suffix_congr (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (view : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle)
    (leftClient rightClient : StateG CellService.Handle source KemSK)
    (clients : clientView leftClient = clientView rightClient) (leftEscape rightEscape : Bool) (escapes : leftEscape = rightEscape)
    (left right : State n source P KemSK × (Nat × (RandomState × Counts)))
    (same : wordProjection direction position left = wordProjection direction position right) :
    coreOut direction position query view leftClient leftEscape <$>
        (countedWord cfg rootIndex target world stop direction position (.low view.parsed (.inl query))).run left =ᵈ
      coreOut direction position query view rightClient rightEscape <$>
        (countedWord cfg rootIndex target world stop direction position (.low view.parsed (.inl query))).run right := by
  have common := word_fixed_congr cfg rootIndex target world stop direction position hcell (.low view.parsed (.inl query)) left right same
  apply fiber_map_congr _ _
    (wordResultView cfg world direction position (.low view.parsed (.inl query)) left.1)
    (wordResultView cfg world direction position (.low view.parsed (.inl query)) right.1)
    _ _ none (common ▸ EvalDistEq.rfl)
  intro actual _ other _ equal
  exact core_out_fiber cfg world direction position hcell query view leftClient rightClient clients leftEscape rightEscape escapes left.1 right.1 actual other equal

/-- Every original ordinary callback has the same full masked projected law from piR-equal states, independently of the stored test bit. -/
theorem core_masked_congr (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (bit : Bool) (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (left right : FlatState n source P KemSK) (same : piR direction position left = piR direction position right) :
    maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inl query))).run left =ᵈ
      maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inl query))).run right := by
  obtain ⟨clients, lowers, escapes⟩ := piR_fields direction position left right same
  rw [record_core_run cfg rootIndex target world stop direction position serverKid bounds bit query left,
    record_core_run cfg rootIndex target world stop direction position serverKid bounds bit query right]
  simp only [map_bind, bind_pure_comp]
  simp only [Functor.map_map, Prod.map_apply, id_eq]
  change ((countedWord cfg rootIndex target world stop direction position .view).run left.1.2 >>= fun seen =>
    coreOut direction position query seen.1 left.1.1 left.2 <$>
      (countedWord cfg rootIndex target world stop direction position (.low seen.1.parsed (.inl query))).run seen.2) =ᵈ
    ((countedWord cfg rootIndex target world stop direction position .view).run right.1.2 >>= fun seen =>
      coreOut direction position query seen.1 right.1.1 right.2 <$>
        (countedWord cfg rootIndex target world stop direction position (.low seen.1.parsed (.inl query))).run seen.2)
  have first := verbatim_word_map_congr cfg rootIndex target world stop direction position hcell .view True.intro
    (fun view projected => (view, projected)) left.1.2 right.1.2 lowers
  apply fiber_bind_congr _ _ (Prod.map id (wordProjection direction position)) (Prod.map id (wordProjection direction position)) _ _ (pure none)
    (first ▸ EvalDistEq.rfl)
  rintro ⟨leftView, leftLower⟩ _ ⟨rightView, rightLower⟩ _ equal
  have views := congrArg Prod.fst equal
  have states := congrArg Prod.snd equal
  change leftView = rightView at views
  change wordProjection direction position leftLower = wordProjection direction position rightLower at states
  cases views
  exact core_suffix_congr cfg rootIndex target world stop direction position hcell query leftView
    left.1.1 right.1.1 clients left.2 right.2 escapes leftLower rightLower states


/-- The actual read continuation updates only the original disclosure history. -/
def readClientNext (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (reply : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK))
    (before : StateG CellService.Handle source KemSK) : StateG CellService.Handle source KemSK :=
  {before with history := RegistrationNativePlatformPublicAdapterLiveDisclosure.note request reply before.history}

omit primitive in
/-- The original same-reply history update respects every kept client field and both transcript views. -/
theorem read_client_next_view (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (reply : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK))
    (left right : StateG CellService.Handle source KemSK) (same : clientView left = clientView right) :
    clientView (readClientNext request reply left) = clientView (readClientNext request reply right) := by
  obtain ⟨flag, tests, native, legacy, fresh, roots, snapshots, history⟩ := client_fields left right same
  change left.ledger.ledger.transcript.map (PqxdhDeploymentInterface.Entry.view .P) =
    right.ledger.ledger.transcript.map (PqxdhDeploymentInterface.Entry.view .P) at legacy
  simp only [readClientNext, clientView, flag, tests, native, legacy, fresh, roots, snapshots, history]

/-- The read result retains its same actual returned client and lower state under the full original mask. -/
noncomputable def readOut (escape : Bool)
    (result : (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × StateG CellService.Handle source KemSK) ×
      (State n source P KemSK × (Nat × (RandomState × Counts)))) :=
  maskOut badR (result.1.1, piR direction position ((result.1.2, result.2), escape))

omit primitive in
/-- Same replies and the complete kept reached coordinates determine the original read observation. -/
theorem read_out_equal
    (reply : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK))
    (leftClient rightClient : StateG CellService.Handle source KemSK) (clients : clientView leftClient = clientView rightClient)
    (leftEscape rightEscape : Bool) (escapes : leftEscape = rightEscape)
    (left right : State n source P KemSK × (Nat × (RandomState × Counts)))
    (same : wordProjection direction position left = wordProjection direction position right) :
    readOut direction position leftEscape ((reply, leftClient), left) =
      readOut direction position rightEscape ((reply, rightClient), right) := by
  simp only [readOut, piR, clients, same, escapes]

/-- A permitted KEM continuation performs exactly its actual Word KEM query and rejoins the same reached lower state. -/
theorem read_kem_run (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (client : StateG CellService.Handle source KemSK) (handle : Nat) (allowed : refused ≠ some handle)
    (before : State n source P KemSK × (Nat × (RandomState × Counts))) :
    (simulateQ (countedWord cfg rootIndex target world stop direction position)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK refused request client (.kem (some handle)))).run before =
      (fun result => ((result.1.map RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret.kem,
        readClientNext request (result.1.map RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret.kem) client), result.2)) <$>
        (countedWord cfg rootIndex target world stop direction position (.kem handle)).run before := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, allowed, ↓reduceIte,
    simulateQ_map, StateT.run_map, bind_pure_comp]
  rfl


omit primitive in
/-- Pure same-reply read continuations retain the complete original masked result. -/
theorem read_return_congr
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (reply : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK))
    (leftClient rightClient : StateG CellService.Handle source KemSK) (clients : clientView leftClient = clientView rightClient)
    (leftEscape rightEscape : Bool) (escapes : leftEscape = rightEscape)
    (left right : State n source P KemSK × (Nat × (RandomState × Counts)))
    (same : wordProjection direction position left = wordProjection direction position right) :
    readOut direction position leftEscape <$>
        (pure ((reply, readClientNext request reply leftClient), left) : ProbComp _) =ᵈ
      readOut direction position rightEscape <$>
        (pure ((reply, readClientNext request reply rightClient), right) : ProbComp _) := by
  apply RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.eq_dist
  simp only [map_pure]
  exact congrArg (fun result => (pure result : ProbComp _))
    (read_out_equal direction position reply _ _ (read_client_next_view request reply leftClient rightClient clients)
      leftEscape rightEscape escapes left right same)

/-- The actual KEM continuation retains the same literal result and full reached projection. -/
theorem read_kem_congr (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (leftClient rightClient : StateG CellService.Handle source KemSK) (clients : clientView leftClient = clientView rightClient)
    (leftEscape rightEscape : Bool) (escapes : leftEscape = rightEscape) (handle : Nat) (allowed : refused ≠ some handle)
    (left right : State n source P KemSK × (Nat × (RandomState × Counts)))
    (same : wordProjection direction position left = wordProjection direction position right) :
    readOut direction position leftEscape <$>
        (simulateQ (countedWord cfg rootIndex target world stop direction position)
          (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK refused request leftClient (.kem (some handle)))).run left =ᵈ
      readOut direction position rightEscape <$>
        (simulateQ (countedWord cfg rootIndex target world stop direction position)
          (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK refused request rightClient (.kem (some handle)))).run right := by
  rw [read_kem_run cfg rootIndex target world stop direction position refused request leftClient handle allowed left,
    read_kem_run cfg rootIndex target world stop direction position refused request rightClient handle allowed right]
  simp only [Functor.map_map]
  have common := verbatim_word_map_congr cfg rootIndex target world stop direction position hcell (.kem handle) True.intro
    (fun reply projected => (reply, projected)) left right same
  apply fiber_map_congr _ _ (Prod.map id (wordProjection direction position)) (Prod.map id (wordProjection direction position)) _ _ none
    (common ▸ EvalDistEq.rfl)
  intro actual _ other _ equal
  have replies := congrArg Prod.fst equal
  have lower := congrArg Prod.snd equal
  change actual.1 = other.1 at replies
  change wordProjection direction position actual.2 = wordProjection direction position other.2 at lower
  change readOut direction position leftEscape
      ((actual.1.map RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret.kem,
        readClientNext request (actual.1.map RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret.kem) leftClient), actual.2) =
    readOut direction position rightEscape
      ((other.1.map RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret.kem,
        readClientNext request (other.1.map RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret.kem) rightClient), other.2)
  rw [← replies]
  exact read_out_equal direction position _ _ _
    (read_client_next_view request _ leftClient rightClient clients) leftEscape rightEscape escapes actual.2 other.2 lower


/-- Every original read continuation respects the kept states, including policy stops, missing/refused KEM handles and actual permitted KEM replies. -/
theorem read_suffix_congr (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (reply : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK)
    (leftClient rightClient : StateG CellService.Handle source KemSK) (clients : clientView leftClient = clientView rightClient)
    (leftEscape rightEscape : Bool) (escapes : leftEscape = rightEscape)
    (left right : State n source P KemSK × (Nat × (RandomState × Counts)))
    (same : wordProjection direction position left = wordProjection direction position right) :
    readOut direction position leftEscape <$>
        (simulateQ (countedWord cfg rootIndex target world stop direction position)
          (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK refused request leftClient reply)).run left =ᵈ
      readOut direction position rightEscape <$>
        (simulateQ (countedWord cfg rootIndex target world stop direction position)
          (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK refused request rightClient reply)).run right := by
  cases reply with
  | policy | stopped =>
      apply RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.eq_dist
      simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, simulateQ_pure, StateT.run_pure, map_pure,
        readOut, piR, clientView, maskOut, badR, true_or, ite_true]
  | value answer =>
      simpa only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, simulateQ_pure, StateT.run_pure, readClientNext] using
        read_return_congr direction position request answer leftClient rightClient clients leftEscape rightEscape escapes left right same
  | kem handle =>
      cases handle with
      | none =>
          simpa only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, pure_bind, simulateQ_pure, StateT.run_pure, readClientNext] using
            read_return_congr direction position request none leftClient rightClient clients leftEscape rightEscape escapes left right same
      | some handle =>
          by_cases excluded : refused = some handle
          · simpa only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, excluded, ↓reduceIte, pure_bind,
              simulateQ_pure, StateT.run_pure, readClientNext] using
              read_return_congr direction position request none leftClient rightClient clients leftEscape rightEscape escapes left right same
          · exact read_kem_congr cfg rootIndex target world stop direction position hcell refused request leftClient rightClient clients
              leftEscape rightEscape escapes handle excluded left right same


/-- The actual read callback runs the original transcript-dependent read and its same reached continuation; reads do not mark first-test escape. -/
theorem record_read_run (bit : Bool) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : FlatState n source P KemSK) :
    (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inr request)).run before = (do
      let answer ← (countedWord cfg rootIndex target world stop direction position (.read before.1.1.ledger.ledger.transcript request)).run before.1.2
      let actual ← (simulateQ (countedWord cfg rootIndex target world stop direction position)
        (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK (some target.2.val) request before.1.1 answer.1)).run answer.2
      pure (actual.1.1, ((actual.1.2, actual.2), before.2))) := by
  change (fun actual => (actual.1, (actual.2, before.2 ||
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape (.inr request) before.1 actual.2))) <$>
      (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith
          (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst bit)
          RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto serverKid bounds (some target.2.val))
        (countedWord cfg rootIndex target world stop direction position) (.inr request)).run before.1 = _
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [Functor.map_map, RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeStep,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger, Bool.and_false, Bool.false_and, Bool.or_false]
  change (fun actual => (actual.1.1, ((actual.1.2, actual.2), before.2))) <$>
      (simulateQ (countedWord cfg rootIndex target world stop direction position)
        (((VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).query
          (.read before.1.1.ledger.ledger.transcript request)) >>=
            RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK (some target.2.val) request before.1.1)).run before.1.2 = _
  let queries := VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK
  let readQuery : VQuery := .read before.1.1.ledger.ledger.transcript request
  let implementation := countedWord cfg rootIndex target world stop direction position
  let next : queries.Range readQuery → OracleComp queries
      (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × StateG CellService.Handle source KemSK) :=
    fun answer => RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK (some target.2.val) request before.1.1 answer
  have unfolded := simulateQ_query_bind implementation (queries.query readQuery) next
  have called : simulateQ implementation (liftM (queries.query readQuery) >>= next) =
      (implementation readQuery >>= fun answer => simulateQ implementation (next answer)) := by
    simpa only [OracleQuery.input_query, OracleQuery.cont_query, monadLift_self, id_eq] using unfolded
  have running := congrArg (fun work : StateT
      (State n source P KemSK × (Nat × (RandomState × Counts))) ProbComp
      (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × StateG CellService.Handle source KemSK) => work.run before.1.2) called
  simp only [StateT.run_bind] at running
  have packaged := congrArg (fun work => (fun actual => (actual.1.1, ((actual.1.2, actual.2), before.2))) <$> work) running
  simp only [map_bind, bind_pure_comp] at packaged ⊢
  convert packaged using 1
  rfl

/-- Actual live reads have the same complete masked projected law from piR-equal states with the two old transcripts kept only through mode P. -/
theorem read_masked_congr (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (bit : Bool) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (left right : FlatState n source P KemSK) (same : piR direction position left = piR direction position right) :
    maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inr request)).run left =ᵈ
      maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inr request)).run right := by
  obtain ⟨clients, lowers, escapes⟩ := piR_fields direction position left right same
  have transcripts := (client_fields left.1.1 right.1.1 clients).2.2.2.1
  rw [record_read_run cfg rootIndex target world stop direction position serverKid bounds bit request left,
    record_read_run cfg rootIndex target world stop direction position serverKid bounds bit request right]
  simp only [map_bind, bind_pure_comp]
  simp only [Functor.map_map, Prod.map_apply, id_eq]
  change ((countedWord cfg rootIndex target world stop direction position (.read left.1.1.ledger.ledger.transcript request)).run left.1.2 >>= fun answer =>
    readOut direction position left.2 <$> (simulateQ (countedWord cfg rootIndex target world stop direction position)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK (some target.2.val) request left.1.1 answer.1)).run answer.2) =ᵈ
    ((countedWord cfg rootIndex target world stop direction position (.read right.1.1.ledger.ledger.transcript request)).run right.1.2 >>= fun answer =>
      readOut direction position right.2 <$> (simulateQ (countedWord cfg rootIndex target world stop direction position)
        (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK (some target.2.val) request right.1.1 answer.1)).run answer.2)
  have first := read_word_map_congr cfg rootIndex target world stop direction position hcell
    left.1.1.ledger.ledger.transcript right.1.1.ledger.ledger.transcript transcripts request
    (fun reply projected => (reply, projected)) left.1.2 right.1.2 lowers
  apply fiber_bind_congr _ _ (Prod.map id (wordProjection direction position)) (Prod.map id (wordProjection direction position)) _ _ (pure none)
    (first ▸ EvalDistEq.rfl)
  rintro ⟨leftReply, leftLower⟩ _ ⟨rightReply, rightLower⟩ _ equal
  have replies := congrArg Prod.fst equal
  have states := congrArg Prod.snd equal
  change leftReply = rightReply at replies
  change wordProjection direction position leftLower = wordProjection direction position rightLower at states
  cases replies
  exact read_suffix_congr cfg rootIndex target world stop direction position hcell (some target.2.val) request leftReply
    left.1.1 right.1.1 clients left.2 right.2 escapes leftLower rightLower states

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coreOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coreOut

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coreOut includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coreClientNext,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.piR]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_out_fiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_out_fiber

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_out_fiber includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_decode_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_client_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_suffix_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_suffix_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_suffix_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fiber_map_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_fixed_congr]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_masked_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_masked_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_masked_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_core_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fiber_bind_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.verbatim_word_map_congr]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.readClientNext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.readClientNext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_client_next_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_client_next_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_client_next_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_fields]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.readOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.readOut

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_out_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_out_equal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_kem_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_kem_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_return_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_return_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_kem_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_kem_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_kem_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.verbatim_word_map_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fiber_map_congr]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_suffix_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_suffix_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_suffix_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_kem_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_return_congr]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_read_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_read_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_read_run includes [
  simulateQ_query_bind]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_masked_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_masked_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_masked_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_read_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_word_map_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fiber_bind_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_suffix_congr]
