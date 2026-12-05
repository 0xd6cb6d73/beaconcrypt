-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealStepsDecision
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord
/-! The actual counter-instrumented Component Word inherits the accepted fixed-reply erasure law through the exact count/stamp swap. Public reply recovery and private client updates use that same joint result and reached state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VQuery VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts countStamp)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (wordWith)
open RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E J : Type} {base : OracleSpec J}
variable [primitive : AdapterSealPrimitive.Operations] {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : Session budget) (world : CellService.World) (stop : Direction → Nat)
variable (direction : Direction) (position : Nat)

/-- The actual fixed reply is paired with the same reached counter/Word/replay projection. -/
noncomputable def wordResultView (query : VQuery) (before : State n source P KemSK)
    (result : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query ×
      (State n source P KemSK × (Nat × (RandomState × Counts)))) :=
  ((fixedVResultView List.length cfg.setup.source world direction position cfg.route
    (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before query (result.1, result.2.1)).1,
    wordProjection direction position result.2)

/-- The fixed reply package projects exactly the same reached Word state in every original query branch. -/
theorem fixed_word_state (query : VQuery) (before : State n source P KemSK)
    (result : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query × State n source P KemSK) :
    (fixedVResultView List.length cfg.setup.source world direction position cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before query result).2 = slotView direction position result.2 := by
  cases query with
  | view | read transcript request | kem handle => rfl
  | low parsed low =>
      cases low with
      | inr refused => cases refused <;> rfl
      | inl publicQuery =>
          cases publicQuery with
          | inl coin => rfl
          | inr command => cases command <;> rfl

/-- The ordinary record adversary keeps every original reply except raw plaintext, which mode P exposes only as success. -/
def publicProject : (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain) →
    RegistrationNativePlatformPublicAdapterInterface.Spec.Range query →
      (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range (.inl query)
  | .inl _, reply => reply
  | .inr command, reply => RegistrationNativeInterface.project .P
      (.inl (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command))) reply

/-- The off-initial Finish decoder keeps the full raw application; its impossible length branch needs no caller witness. -/
def finishBytes (reply : Option (Pqxdh.Bytes ⊕ Nat)) : Option Pqxdh.Bytes :=
  reply.bind fun value => match value with | .inl bytes => some bytes | .inr _ => none

/-- Decode the exact original public mode-P reply from the fixed erasure carrier. -/
noncomputable def publicDecoder (parsed : Nat) :
    (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain) →
    FixedVReply (source := source) (KemSK := KemSK) Nat (.low parsed (.inl query)) →
      (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range (.inl query)
  | .inl _, result => result.2.1
  | .inr (.create _ _ _), result => result.2.1
  | .inr (.bundle _), result => result.2.1
  | .inr (.accept _), result => result.2.1
  | .inr (.build _ _), result => result.2.1
  | .inr (.finish _ _), result => finishBytes result.2.1
  | .inr (.hmac _ _), result => result.2.1
  | .inr (.hash _), result => result.2.1
  | .inr (.serverSend _ _), result => result.2.1
  | .inr (.serverRaw _), result => RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.openSome result.1 result.2.1
  | .inr (.beaconSend _ _), result => result.2.1
  | .inr (.beaconRaw _ _), result => RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.openSome result.1 result.2.1

omit primitive in
/-- Outside the initial Server-to-Beacon cell the actual reached physical state never erases a Finish application. -/
theorem offsite_finish_flag (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (owner : Nat) (before : State n source P KemSK) : finishPhysicalErase direction position owner before = false := by
  have off : initialSite direction position = false := by
    simp only [initialSite, hcell, decide_false]
  simp only [finishPhysicalErase, off, Bool.false_eq_true, ↓reduceIte]

/-- The fixed erasure reply keeps the original public reply, all ordered observations and the same reached state at every permitted record site. -/
theorem public_decode_view (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (before : State n source P KemSK)
    (result : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range (.low parsed (.inl query)))
    (after : State n source P KemSK) :
    publicDecoder (source := source) (KemSK := KemSK) parsed query
      (fixedVResultView List.length cfg.setup.source world direction position cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before (.low parsed (.inl query)) (result, after)).1 =
        publicProject query result.1 ∧
      (fixedVResultView List.length cfg.setup.source world direction position cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before (.low parsed (.inl query)) (result, after)).1.2.2 = result.2 := by
  cases query with
  | inl coin => exact ⟨rfl, rfl⟩
  | inr command =>
      cases command with
      | create _ _ _ | bundle _ | accept _ | build _ _ | hmac _ _ | hash _ | serverSend _ _ | beaconSend _ _ => exact ⟨rfl, rfl⟩
      | serverRaw raw =>
          exact ⟨RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.open_some List.length _ result.1, rfl⟩
      | beaconRaw owner raw =>
          exact ⟨RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.open_some List.length _ result.1, rfl⟩
      | finish owner raw =>
          constructor
          · simp only [publicDecoder, finishBytes, fixedVResultView, vResultView, lowResultView, rawTypedResultView,
              typedResultView, projectObservedFinish, offsite_finish_flag direction position hcell,
              finishReplyView, RegistrationNativeRawAdapter.resultOption, publicProject,
              RegistrationNativeInterface.project, PqxdhDeploymentInterface.project]
            cases result.1 <;> rfl
          · rfl

omit primitive in
/-- The private root update inspects only the mode-P-kept Build/Finish replies; raw receive contents never influence it. -/
theorem update_public_view (lastOf : List (Option CellService.Handle) → Option CellService.Handle)
    (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (left right : RegistrationNativePlatformPublicAdapterInterface.Spec.Range query)
    (same : publicProject query left = publicProject query right)
    (observations : List (Option CellService.Handle)) (tokens : Nat → Option CellService.Handle)
    (roots : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Roots CellService.Handle) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.updateG (.inl query) left (lastOf observations) tokens roots =
      RegistrationNativePlatformPublicAdapterLiveFsHandleClient.updateG (.inl query) right (lastOf observations) tokens roots := by
  cases query with
  | inl coin => rfl
  | inr command =>
      cases command with
      | create _ _ _ | bundle _ | accept _ | hmac _ _ | hash _ | serverSend _ _ | serverRaw _ | beaconSend _ _ | beaconRaw _ _ => rfl
      | build handle application =>
          change left = right at same
          rw [same]
      | finish owner raw =>
          change left = right at same
          rw [same]

omit primitive in
/-- The literal reached private-client update depends only on the mode-P reply, kept entering fields and same actual observations/view. -/
theorem after_low_public_view (lastOf : List (Option CellService.Handle) → Option CellService.Handle)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (leftReply rightReply : RegistrationNativePlatformPublicAdapterInterface.Spec.Range query)
    (replies : publicProject query leftReply = publicProject query rightReply)
    (observations : List (Option CellService.Handle))
    (view : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle)
    (left right : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (same : clientView left = clientView right) :
    clientView (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG lastOf scope (.inl query) leftReply observations view left) =
      clientView (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG lastOf scope (.inl query) rightReply observations view right) := by
  obtain ⟨flag, tests, native, legacy, fresh, roots, snapshots, history⟩ := client_fields left right same
  change left.ledger.ledger.transcript.map (PqxdhDeploymentInterface.Entry.view .P) =
    right.ledger.ledger.transcript.map (PqxdhDeploymentInterface.Entry.view .P) at legacy
  simp only [clientView, RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG,
    flag, tests, native, legacy, fresh, roots, snapshots, history,
    update_public_view lastOf query leftReply rightReply replies observations view.tokens right.roots]

/-- Every actual counted Word query has the same full projected law from projection-equal states, with a fixed reply carrier. -/
theorem word_fixed_congr (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (query : VQuery)
    (left right : State n source P KemSK × (Nat × (RandomState × Counts)))
    (same : wordProjection direction position left = wordProjection direction position right) :
    wordResultView cfg world direction position query left.1 <$>
        (wordWith cfg rootIndex target world stop direction position
          (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto) query).run left =
      wordResultView cfg world direction position query right.1 <$>
        (wordWith cfg rootIndex target world stop direction position
          (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto) query).run right := by
  rcases left with ⟨leftWord, leftNext, leftRandom, leftCounts⟩
  rcases right with ⟨rightWord, rightNext, rightRandom, rightCounts⟩
  have law := per_query_congr_stamped List.length countStamp count_class cfg rootIndex target direction position
    (length_fits direction position hcell) RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode
    cfg.setup.source.crypto world stop query leftWord rightWord leftNext rightNext
    (leftCounts, leftRandom) (rightCounts, rightRandom) same
  have mapped := congrArg (fun work => (fun result =>
    (result.1.1, result.1.2, result.2.1, result.2.2.1, result.2.2.2.1, result.2.2.2.2)) <$> work) law
  rw [word_counted_stamped cfg rootIndex target world stop direction position,
    word_counted_stamped cfg rootIndex target world stop direction position]
  simpa only [wordResultView, wordProjection, stampedStateProjection, Functor.map_map, Prod.map_def, Function.comp_apply, id_eq, Prod.swap, fixed_word_state] using mapped


/-- Every public low callback has the same joint public reply, actual observations and full reached projection; arbitrary deterministic client commits can be applied afterward. -/
theorem public_word_map_congr {Y : Type} (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (G : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range (.inl query) →
      List (Option CellService.Handle) → ViewType (wordProjection (n := n) (source := source) (P := P) (KemSK := KemSK) direction position) → Y)
    (left right : State n source P KemSK × (Nat × (RandomState × Counts)))
    (same : wordProjection direction position left = wordProjection direction position right) :
    (fun result => G (publicProject query result.1.1) result.1.2 (wordProjection direction position result.2)) <$>
        (wordWith cfg rootIndex target world stop direction position
          (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto) (.low parsed (.inl query))).run left =
      (fun result => G (publicProject query result.1.1) result.1.2 (wordProjection direction position result.2)) <$>
        (wordWith cfg rootIndex target world stop direction position
          (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto) (.low parsed (.inl query))).run right := by
  let decode : FixedVReply (source := source) (KemSK := KemSK) Nat (.low parsed (.inl query)) ×
      ViewType (wordProjection (n := n) (source := source) (P := P) (KemSK := KemSK) direction position) → Y :=
    fun result => G (publicDecoder parsed query result.1) result.1.2.2 result.2
  have project (before : State n source P KemSK)
      (result : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range (.low parsed (.inl query)) ×
        (State n source P KemSK × (Nat × (RandomState × Counts)))) :
      decode (wordResultView cfg world direction position (.low parsed (.inl query)) before result) =
        G (publicProject query result.1.1) result.1.2 (wordProjection direction position result.2) := by
    have viewed := public_decode_view cfg world direction position hcell parsed query before result.1 result.2.1
    dsimp only [decode, wordResultView]
    rw [viewed.1, viewed.2]
  have law := word_fixed_congr cfg rootIndex target world stop direction position hcell (.low parsed (.inl query)) left right same
  have mapped := congrArg (fun work => decode <$> work) law
  simpa only [Functor.map_map, Function.comp_def, project] using mapped


/-- View, read and KEM replies are retained literally by the fixed erasure carrier. -/
def VerbatimReply : VQuery → Prop
  | .low _ _ => False
  | _ => True

/-- The non-low fixed reply carrier contains the exact original reply with no cast or representative. -/
def verbatimDecoder (query : VQuery) (plain : VerbatimReply query) :
    FixedVReply (source := source) (KemSK := KemSK) Nat query →
      (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query := by
  cases query with
  | view | read transcript request | kem handle => exact fun result => result.2
  | low parsed query => exact False.elim plain

/-- The original public view/read/KEM reply is recovered from every same reached result. -/
theorem verbatim_decode_view (query : VQuery) (plain : VerbatimReply query) (before : State n source P KemSK)
    (result : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query × State n source P KemSK) :
    verbatimDecoder query plain (fixedVResultView List.length cfg.setup.source world direction position cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before query result).1 = result.1 := by
  cases query with
  | view | read transcript request | kem handle => rfl
  | low parsed query => exact False.elim plain

/-- Non-low Word queries retain their literal reply jointly with the full reached projection. -/
theorem verbatim_word_map_congr {Y : Type} (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (query : VQuery) (plain : VerbatimReply query)
    (G : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query →
      ViewType (wordProjection (n := n) (source := source) (P := P) (KemSK := KemSK) direction position) → Y)
    (left right : State n source P KemSK × (Nat × (RandomState × Counts)))
    (same : wordProjection direction position left = wordProjection direction position right) :
    (fun result => G result.1 (wordProjection direction position result.2)) <$>
        (wordWith cfg rootIndex target world stop direction position
          (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto) query).run left =
      (fun result => G result.1 (wordProjection direction position result.2)) <$>
        (wordWith cfg rootIndex target world stop direction position
          (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto) query).run right := by
  let decode : FixedVReply (source := source) (KemSK := KemSK) Nat query ×
      ViewType (wordProjection (n := n) (source := source) (P := P) (KemSK := KemSK) direction position) → Y :=
    fun result => G (verbatimDecoder query plain result.1) result.2
  have project (before : State n source P KemSK)
      (result : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query ×
        (State n source P KemSK × (Nat × (RandomState × Counts)))) :
      decode (wordResultView cfg world direction position query before result) = G result.1 (wordProjection direction position result.2) := by
    dsimp only [decode, wordResultView]
    rw [verbatim_decode_view cfg world direction position query plain before (result.1, result.2.1)]
  have law := word_fixed_congr cfg rootIndex target world stop direction position hcell query left right same
  have mapped := congrArg (fun work => decode <$> work) law
  simpa only [Functor.map_map, Function.comp_def, project] using mapped


/-- Actual Word reads with mode-P-equivalent transcripts retain the same literal reply and projected reached state. -/
theorem read_word_map_congr {Y : Type} (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (leftTranscript rightTranscript : List PqxdhDeploymentInterface.Entry)
    (transcripts : PqxdhDeploymentTranscript.SameView leftTranscript rightTranscript)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (G : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK →
      ViewType (wordProjection (n := n) (source := source) (P := P) (KemSK := KemSK) direction position) → Y)
    (left right : State n source P KemSK × (Nat × (RandomState × Counts)))
    (same : wordProjection direction position left = wordProjection direction position right) :
    (fun result => G result.1 (wordProjection direction position result.2)) <$>
        (wordWith cfg rootIndex target world stop direction position
          (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto) (.read leftTranscript request)).run left =
      (fun result => G result.1 (wordProjection direction position result.2)) <$>
        (wordWith cfg rootIndex target world stop direction position
          (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto) (.read rightTranscript request)).run right := by
  rw [interpreted_read_view cfg rootIndex target world stop direction position
    (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
    leftTranscript rightTranscript transcripts request left]
  exact verbatim_word_map_congr cfg rootIndex target world stop direction position hcell (.read rightTranscript request) True.intro G left right same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.wordResultView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.wordResultView

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.wordResultView includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fixedVResultView,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.wordProjection]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fixed_word_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fixed_word_state

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.publicProject' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.publicProject

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.publicProject includes [
  BeaconcryptCore.Computational.RegistrationNativeInterface.project]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.finishBytes' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.finishBytes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.publicDecoder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.publicDecoder

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.publicDecoder includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.finishBytes,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.openSome]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.offsite_finish_flag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.offsite_finish_flag

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.offsite_finish_flag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialSite]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_decode_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_decode_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_decode_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.open_some,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.offsite_finish_flag]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.update_public_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.update_public_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.after_low_public_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.after_low_public_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.after_low_public_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.update_public_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_fields]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_fixed_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_fixed_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_fixed_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.per_query_congr_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_counted_stamped]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_word_map_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_word_map_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_word_map_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_fixed_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_decode_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.VerbatimReply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.VerbatimReply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.verbatimDecoder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.verbatimDecoder

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.verbatim_decode_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.verbatim_decode_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.verbatim_word_map_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.verbatim_word_map_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.verbatim_word_map_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_fixed_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.verbatim_decode_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_word_map_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_word_map_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_word_map_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.interpreted_read_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.verbatim_word_map_congr]
