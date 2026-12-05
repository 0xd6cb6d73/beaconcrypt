-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealStepsSecrecy
/-! The first-test comparison uses the accepted payload-only masked send law with the original counters and produced journal. Every query-local known-key flag is related to the actual original whole-query escape; no entering counter cut is moved past the real coin. -/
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



open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (CoreState innerFlat)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger (ledgerImplWith drawConst)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
local notation "codecP" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

open RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

omit primitive in
/-- The approved joint view retains the first-test phase, both actual analysis counts and the literal produced-frame journal. -/
theorem core_view_fields (left right : CoreState n source P KemSK (RandomState × Counts))
    (same : coreProjection direction position left = coreProjection direction position right) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.first left = RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.first right ∧
      left.2.2.2.2 = right.2.2.2.2 ∧
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.produced left = RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.produced right := by
  have clients := congrArg Prod.fst same
  have words := congrArg Prod.snd same
  change clientView left.1 = clientView right.1 at clients
  change wordProjection direction position left.2 = wordProjection direction position right.2 at words
  have tests := (client_fields left.1 right.1 clients).2.1
  have first := congrArg Option.isNone tests
  simp only [Option.isNone_map] at first
  have counts := congrArg (fun viewed => viewed.2.2.1) words
  have produced := congrArg (fun viewed => viewed.1.1.1.1.world.world.produced.length) words
  exact ⟨first, counts, produced⟩

omit primitive in
/-- The original query-local escape predicate is determined by the complete approved entering and reached joint views. -/
theorem core_escape_view (query : (AdversarySpec source KemSK).Domain)
    (leftBefore rightBefore leftAfter rightAfter : CoreState n source P KemSK (RandomState × Counts))
    (before : coreProjection direction position leftBefore = coreProjection direction position rightBefore)
    (after : coreProjection direction position leftAfter = coreProjection direction position rightAfter) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query leftBefore leftAfter =
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query rightBefore rightAfter := by
  have entering := core_view_fields direction position leftBefore rightBefore before
  have reached := core_view_fields direction position leftAfter rightAfter after
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeStep,
    entering.1, entering.2.1, reached.2.1, entering.2.2, reached.2.2]
  cases query with
  | inr request => rfl
  | inl publicQuery =>
      cases publicQuery with
      | inl core => rfl
      | inr secrecy => cases secrecy <;> rfl

omit primitive in
/-- The original outer sticky escape is also determined by the same joint views, with the original entering cut. -/
theorem outer_escape_view (query : (AdversarySpec source KemSK).Domain)
    (leftBefore rightBefore : FlatState n source P KemSK)
    (before : piR direction position leftBefore = piR direction position rightBefore)
    (leftAfter rightAfter : CoreState n source P KemSK (RandomState × Counts))
    (after : coreProjection direction position leftAfter = coreProjection direction position rightAfter) :
    (leftBefore.2 || RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query leftBefore.1 leftAfter) =
      (rightBefore.2 || RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query rightBefore.1 rightAfter) := by
  obtain ⟨clients, words, escapes⟩ := piR_fields direction position leftBefore rightBefore before
  have current : coreProjection direction position leftBefore.1 = coreProjection direction position rightBefore.1 := Prod.ext clients words
  rw [escapes, core_escape_view direction position query leftBefore.1 rightBefore.1 leftAfter rightAfter current after]

omit primitive in
/-- At the private send commit the payload only selects an original send constructor; the same test scope, reply and observations have the same literal client update. -/
theorem send_after_payload_equal
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (destination : SendTarget) (left right : Pqxdh.Bytes) (reply : Option RawCtxSourceSend.Encrypted)
    (observations : List (Option CellService.Handle))
    (view : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle)
    (before : StateG CellService.Handle source KemSK) :
    sendAfterLow scope destination left reply observations view before = sendAfterLow scope destination right reply observations view before := by
  cases destination <;> by_cases leftFits : left.length ≤ Usize.max <;> by_cases rightFits : right.length ≤ Usize.max <;>
    simp only [sendAfterLow, leftFits, rightFits, ↓reduceDIte,
      RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG,
      RegistrationNativePlatformPublicAdapterLiveFsHandleClient.updateG,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.isSend]

omit primitive in
/-- The same captured test scope and actual send result retain the same client view across both payloads and bit-erased entering states. -/
theorem send_after_payload_view
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (destination : SendTarget) (left right : Pqxdh.Bytes) (reply : Option RawCtxSourceSend.Encrypted)
    (observations : List (Option CellService.Handle))
    (view : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle)
    (leftBefore rightBefore : StateG CellService.Handle source KemSK) (same : clientView leftBefore = clientView rightBefore) :
    clientView (sendAfterLow scope destination left reply observations view leftBefore) =
      clientView (sendAfterLow scope destination right reply observations view rightBefore) := by
  rw [send_after_payload_equal scope destination left right reply observations view leftBefore]
  exact send_after_low_view scope destination right reply observations view leftBefore rightBefore same

/-- The actual original paired send result retains encrypted reply, observations, reached Word, Known counter, analysis counts, query-local known flag and replay. -/
abbrev PairedSendResult (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  ((Option RawCtxSourceSend.Encrypted × List (Option CellService.Handle)) × State n source P KemSK) ×
    (Nat × ((Counts × Bool) × RandomState))

/-- The same original Word send interpreted by the accepted paired stamp, from the actual original entering lower state. -/
noncomputable def pairedSend (parsed : Nat) (destination : SendTarget) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK × (Nat × (RandomState × Counts))) : ProbComp (PairedSendResult n source P KemSK) :=
  (simulateQ (stampedKnownReduction (pairKnownSeen RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.countStamp)
      RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
    (simulateQ (evaluateCells cfg.setup.source world stop direction position)
      ((sendWordWork cfg rootIndex parsed target destination plaintext).run before.1))).run
        (before.2.1, (before.2.2.2, false), before.2.2.1)

/-- The exact accepted send projection preserves the paired counter and query-local flag with the same reached reply/Word/replay. -/
def pairedSendView (result : PairedSendResult n source P KemSK) :=
  ((result.1.1, slotView direction position result.1.2),
    (result.2.1, (result.2.2.1, (result.2.2.2.1, receiveView List.length result.2.2.2.2))))

/-- Forget only the auxiliary query-local known flag and restore the original actual counter-last state association. -/
def dropPairedSend (result : PairedSendResult n source P KemSK) :
    (Option RawCtxSourceSend.Encrypted × List (Option CellService.Handle)) ×
      (State n source P KemSK × (Nat × (RandomState × Counts))) :=
  (result.1.1, (result.1.2, (result.2.1, (result.2.2.2, result.2.2.1.1))))

/-- The first-test payload comparison consumes the accepted record send export, retaining every original refusal and the full paired result. -/
theorem paired_send_step (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (parsed : Nat) (destination : SendTarget) (left right : Pqxdh.Bytes) (payload : left.length = right.length)
    (leftBefore rightBefore : State n source P KemSK × (Nat × (RandomState × Counts)))
    (same : wordProjection direction position leftBefore = wordProjection direction position rightBefore) :
    maskStampedOutcome <$> pairedSendView direction position <$>
        pairedSend cfg rootIndex target world stop direction position parsed destination left leftBefore =ᵈ
      maskStampedOutcome <$> pairedSendView direction position <$>
        pairedSend cfg rootIndex target world stop direction position parsed destination right rightBefore := by
  have law := record_step_stamped List.length RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.countStamp count_class
    cfg rootIndex parsed target RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto world stop
    direction position (length_fits direction position hcell) destination left right payload leftBefore.1 rightBefore.1
    leftBefore.2.1 rightBefore.2.1 leftBefore.2.2.2 rightBefore.2.2.2 leftBefore.2.2.1 rightBefore.2.2.1 same
  convert law using 1 <;> rfl

/-- The actual counted Word send is exactly the same paired computation after forgetting only its auxiliary known flag and swapping the lower tuple. -/
theorem send_low_word_paired (parsed : Nat) (destination : SendTarget) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK × (Nat × (RandomState × Counts))) :
    (sendLowWord cfg rootIndex target world stop direction position parsed destination plaintext).run before =
      dropPairedSend <$> pairedSend cfg rootIndex target world stop direction position parsed destination plaintext before := by
  by_cases bounded : plaintext.length ≤ Usize.max
  · cases destination with
    | server key =>
        have law := word_paired cfg rootIndex target world stop direction position
          RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto
          (.low parsed (.inl (.inr (.serverSend key (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded)))))
          before.1 before.2.1 ((before.2.2.2, false), before.2.2.1)
        simp only [sendLowWord, bounded, ↓reduceDIte]
        convert law using 1
        simp only [pairedSend, sendWordWork, bounded, ↓reduceDIte]
        rfl
    | beacon owner =>
        have law := word_paired cfg rootIndex target world stop direction position
          RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto
          (.low parsed (.inl (.inr (.beaconSend owner (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded)))))
          before.1 before.2.1 ((before.2.2.2, false), before.2.2.1)
        simp only [sendLowWord, bounded, ↓reduceDIte]
        convert law using 1
        simp only [pairedSend, sendWordWork, bounded, ↓reduceDIte]
        rfl
  · cases destination with
    | server key =>
        have law := word_paired cfg rootIndex target world stop direction position
          RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto
          (.low parsed (.inr (.serverSend key plaintext bounded))) before.1 before.2.1 ((before.2.2.2, false), before.2.2.1)
        simp only [sendLowWord, bounded, ↓reduceDIte]
        convert law using 1
        simp only [pairedSend, sendWordWork, bounded, ↓reduceDIte]
        rfl
    | beacon owner =>
        have law := word_paired cfg rootIndex target world stop direction position
          RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto
          (.low parsed (.inr (.beaconSend owner plaintext bounded))) before.1 before.2.1 ((before.2.2.2, false), before.2.2.1)
        simp only [sendLowWord, bounded, ↓reduceDIte]
        convert law using 1
        simp only [pairedSend, sendWordWork, bounded, ↓reduceDIte]
        rfl

/-- A raised query-local known flag witnesses a strict increase of the same actual known-seal counter in the paired send. -/
theorem paired_known_increase (parsed : Nat) (destination : SendTarget) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK × (Nat × (RandomState × Counts)))
    (result : PairedSendResult n source P KemSK)
    (reached : result ∈ support (pairedSend cfg rootIndex target world stop direction position parsed destination plaintext before))
    (raised : result.2.2.1.2 = true) : before.2.2.2.2 < result.2.2.1.1.2 := by
  have initial : RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.SeenInv before.2.2.2.2 (before.2.2.2, false) :=
    ⟨Nat.le_refl _, by intro impossible; cases impossible⟩
  have after := RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.seen_run
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto before.2.2.2.2
    (simulateQ (evaluateCells cfg.setup.source world stop direction position)
      ((sendWordWork cfg rootIndex parsed target destination plaintext).run before.1))
    before.2.1 ((before.2.2.2, false), before.2.2.1) initial result reached
  exact after.2 raised

omit primitive in
/-- The actual coin changes its bill and read history but preserves every original entering quantity read by the whole-query escape predicate. -/
theorem core_escape_coin_cut (query : (AdversarySpec source KemSK).Domain)
    (before after : CoreState n source P KemSK (RandomState × Counts)) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query before after =
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coinNext before) after := by
  cases query with
  | inr request => rfl
  | inl publicQuery =>
      cases publicQuery with
      | inl core => rfl
      | inr secrecy => cases secrecy <;> rfl

omit primitive in
/-- The original entering mask/read before a send preserves the same known/selected/produced cut; no counter cut is changed. -/
theorem core_escape_read_cut (query : (AdversarySpec source KemSK).Domain)
    (before after : CoreState n source P KemSK (RandomState × Counts)) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query before after =
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query
        (before.1, (afterRead before.2.1, before.2.2)) after := by
  cases query with
  | inr request => rfl
  | inl publicQuery =>
      cases publicQuery with
      | inl core => rfl
      | inr secrecy => cases secrecy <;> rfl

omit primitive in
/-- The reached private-client ledger commit does not alter any reached quantity read by the original escape predicate. -/
theorem core_escape_after_client (query : (AdversarySpec source KemSK).Domain)
    (before : CoreState n source P KemSK (RandomState × Counts))
    (left right : StateG CellService.Handle source KemSK)
    (after : State n source P KemSK × (Nat × (RandomState × Counts))) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query before (left, after) =
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query before (right, after) := by
  rfl

omit primitive in
/-- An erased accepted send outcome is exactly a raised actual query-local known flag. -/
theorem paired_mask_none_known (result : PairedSendResult n source P KemSK)
    (missing : maskStampedOutcome (pairedSendView direction position result) = none) : result.2.2.1.2 = true := by
  have absent := congrArg Option.isNone missing
  simpa only [maskStampedOutcome, pairedSendView, maskKnownSeen_isNone, Option.isNone_none] using absent

/-- A supported known-seal masked send necessarily raises the original whole-query escape from its actual first-test cut. -/
theorem paired_known_escape (parsed : Nat) (destination : SendTarget) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK × (Nat × (RandomState × Counts)))
    (query : (AdversarySpec source KemSK).Domain) (beforeClient afterClient : StateG CellService.Handle source KemSK)
    (first : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.first (beforeClient, before) = true)
    (triggered : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger query (beforeClient, before) = true)
    (result : PairedSendResult n source P KemSK)
    (reached : result ∈ support (pairedSend cfg rootIndex target world stop direction position parsed destination plaintext before))
    (raised : result.2.2.1.2 = true) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query (beforeClient, before) (afterClient, (dropPairedSend result).2) = true := by
  have increase := paired_known_increase cfg rootIndex target world stop direction position parsed destination plaintext before result reached raised
  have known : decide (before.2.2.2.2 < result.2.2.1.1.2) = true := by simpa using increase
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeStep,
    first, triggered, dropPairedSend, Bool.true_and]
  exact Bool.or_eq_true_iff.mpr (Or.inl known)

/-- The actual original public view queried immediately before a send. -/
noncomputable def currentSendView (before : State n source P KemSK × (Nat × (RandomState × Counts))) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle :=
  RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.view (maskNative before.1.1.1)

/-- The actual view/read prefix preserves every lower counter and applies only its original current Word mask. -/
def currentSendBefore (before : State n source P KemSK × (Nat × (RandomState × Counts))) :
    State n source P KemSK × (Nat × (RandomState × Counts)) :=
  (afterRead before.1, before.2)

include primitive cfg rootIndex target world stop in
/-- Same kept entering Word states give the same actual pre-send public view and the same projected masked current state. -/
theorem current_send_view_congr (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (left right : State n source P KemSK × (Nat × (RandomState × Counts)))
    (same : wordProjection direction position left = wordProjection direction position right) :
    currentSendView left = currentSendView right ∧
      wordProjection direction position (currentSendBefore left) = wordProjection direction position (currentSendBefore right) := by
  have law := verbatim_word_map_congr cfg rootIndex target world stop direction position hcell .view True.intro
    (fun reply projected => (reply, projected)) left right same
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.word_view cfg rootIndex target world stop direction position left,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.word_view cfg rootIndex target world stop direction position right] at law
  exact Prod.mk.inj ((OracleComp.pure_inj _ _).mp law)

/-- The original private commit of one paired send retains its actual reply, observations and reached lower state. -/
noncomputable def pairedSendCore
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (destination : SendTarget) (plaintext : Pqxdh.Bytes)
    (before : CoreState n source P KemSK (RandomState × Counts)) (result : PairedSendResult n source P KemSK) :
    Option RawCtxSourceSend.Encrypted × CoreState n source P KemSK (RandomState × Counts) :=
  (result.1.1.1, (sendAfterLow scope destination plaintext result.1.1.1 result.1.1.2 (currentSendView before.2) before.1,
    (dropPairedSend result).2))

/-- The complete original view/send/private-update callback is exactly that same paired computation, with no replaced execution or independent pairing. -/
theorem send_below_paired
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (destination : SendTarget) (plaintext : Pqxdh.Bytes)
    (before : CoreState n source P KemSK (RandomState × Counts)) :
    sendBelow cfg rootIndex target world stop direction position scope destination plaintext before =
      pairedSendCore scope destination plaintext before <$>
        pairedSend cfg rootIndex target world stop direction position (currentSendView before.2).parsed destination plaintext (currentSendBefore before.2) := by
  have viewed : (countedWord cfg rootIndex target world stop direction position .view).run before.2 =
      pure (currentSendView before.2, currentSendBefore before.2) :=
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.word_view cfg rootIndex target world stop direction position before.2
  unfold sendBelow
  rw [viewed]
  change (do
    let actual ← (sendLowWord cfg rootIndex target world stop direction position (currentSendView before.2).parsed destination plaintext).run (currentSendBefore before.2)
    pure (actual.1.1, (sendAfterLow scope destination plaintext actual.1.1 actual.1.2 (currentSendView before.2) before.1, actual.2))) = _
  rw [send_low_word_paired]
  simp only [bind_pure_comp]
  rw [Functor.map_map]
  rfl

omit primitive in
/-- A retained masked value is the exact original value, with no cast or representative choice. -/
theorem known_mask_some_value {A : Type} (seen : Bool) (value expected : A)
    (given : maskKnownSeen seen value = some expected) : value = expected := by
  cases seen with
  | false => exact Option.some.inj given
  | true => cases given

omit primitive in
/-- The full retained paired view determines the same actual reply/observations and complete counter-last reached Word projection. -/
theorem paired_view_projection (left right : PairedSendResult n source P KemSK)
    (same : pairedSendView direction position left = pairedSendView direction position right) :
    (left.1.1, wordProjection direction position (dropPairedSend left).2) =
      (right.1.1, wordProjection direction position (dropPairedSend right).2) := by
  exact congrArg (fun viewed => (viewed.1.1, (viewed.1.2, viewed.2.1, viewed.2.2.1.1, viewed.2.2.2))) same

omit primitive in
/-- Matching actual retained fibers of the accepted masked send law keep that same full reply and reached projection jointly. -/
theorem paired_some_projection (left right : PairedSendResult n source P KemSK)
    (view : ViewType (pairedSendView (n := n) (source := source) (P := P) (KemSK := KemSK) direction position))
    (leftGiven : maskStampedOutcome (pairedSendView direction position left) = some view)
    (rightGiven : maskStampedOutcome (pairedSendView direction position right) = some view) :
    (left.1.1, wordProjection direction position (dropPairedSend left).2) =
      (right.1.1, wordProjection direction position (dropPairedSend right).2) := by
  have leftValue := known_mask_some_value _ _ view leftGiven
  have rightValue := known_mask_some_value _ _ view rightGiven
  exact paired_view_projection direction position left right (leftValue.trans rightValue.symm)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_view_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_view_fields
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_view_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_fields]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_escape_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_escape_view
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_escape_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_view_fields]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.outer_escape_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.outer_escape_view
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.outer_escape_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_escape_view]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_after_payload_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_after_payload_equal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_after_payload_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_after_payload_view
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_after_payload_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_after_payload_equal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_after_low_view]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.PairedSendResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.PairedSendResult
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.pairedSend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.pairedSend
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.pairedSendView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.pairedSendView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.dropPairedSend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.dropPairedSend
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_send_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_send_step
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_send_step includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_step_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.count_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.length_fits]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_low_word_paired' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_low_word_paired
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_low_word_paired includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_paired]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_known_increase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_known_increase
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_known_increase includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.seen_run]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_escape_coin_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_escape_coin_cut
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_escape_read_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_escape_read_cut
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_escape_after_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_escape_after_client
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_mask_none_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_mask_none_known
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_mask_none_known includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskKnownSeen_isNone]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_known_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_known_escape
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_known_escape includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_known_increase]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.currentSendView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.currentSendView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.currentSendBefore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.currentSendBefore
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.current_send_view_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.current_send_view_congr
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.current_send_view_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.verbatim_word_map_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.word_view,
  OracleComp.pure_inj]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.pairedSendCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.pairedSendCore
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_below_paired' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_below_paired
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_below_paired includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_low_word_paired,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.word_view]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.known_mask_some_value' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.known_mask_some_value
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_view_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_view_projection
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_some_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_some_projection
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_some_projection includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.known_mask_some_value,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_view_projection]
