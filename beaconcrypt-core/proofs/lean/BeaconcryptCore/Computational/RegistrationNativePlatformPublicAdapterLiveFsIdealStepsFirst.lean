-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealStepsTests
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealStepsChallenge
/-! The first admitted test keeps its actual coin, reached coin effects and original send callback. The accepted masked send comparison is transported through the same actual private/native ledger commits and original entering escape cut. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin (coinNext)

/-- The actual first-test legacy commit keeps its original query/reply/fresh log and stores exactly the chosen bit, first handle and count one. -/
def firstLegacy (before : PqxdhDeploymentSecrecy.Ledger) (handle : PqxdhDeploymentInterface.Handle)
    (left right : Pqxdh.Bytes) (bit : Bool) (reply : Option RawCtxSourceSend.Encrypted) : PqxdhDeploymentSecrecy.Ledger :=
  {before.record (.inr (.test handle left right)) reply with test := some ⟨bit, handle, 1⟩}

/-- The actual first-test native commit is made into the same reached send client and lower state. -/
def firstCore (before : CoreState n source P KemSK (RandomState × Counts)) (bit : Bool)
    (handle : PqxdhDeploymentInterface.Handle) (left right : Pqxdh.Bytes)
    (sent : Option RawCtxSourceSend.Encrypted × CoreState n source P KemSK (RandomState × Counts)) :
    CoreState n source P KemSK (RandomState × Counts) :=
  (secrecyPost before (.test handle left right)
    ((sent.1, firstLegacy before.1.ledger.ledger handle left right bit sent.1), sent.2)).2

/-- The exact final first-test result keeps the original whole-query escape cut at the original entering state. -/
noncomputable def firstPost (before : FlatState n source P KemSK) (bit : Bool)
    (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (sent : Option RawCtxSourceSend.Encrypted × CoreState n source P KemSK (RandomState × Counts)) :
    Option RawCtxSourceSend.Encrypted × FlatState n source P KemSK :=
  let after := firstCore before.1 bit handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right) sent
  (sent.1, (after, before.2 || RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape
    (.inl (.inr (.test handle left right))) before.1 after))

/-- Under the original first-test admission, the fixed-bit program still performs the real Fin 2 coin and all its actual coinNext effects before the original send. -/
theorem legacy_first_fixed_run
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (left right : Pqxdh.Bytes)
    (before : CoreState n source P KemSK (RandomState × Counts))
    (waiting : before.1.ledger.ledger.test = none) (admitted : PqxdhDeploymentSecrecy.Admissible left right) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position scope)
      ((ledgerImplWith (drawConst bit) cfg.setup.source.crypto codecP serverKid bounds (.inr (.test handle left right))).run before.1.ledger.ledger)).run before =
      (($ᵗ (Fin 2) : ProbComp (Fin 2)) >>= fun _ =>
        (fun sent => ((sent.1, firstLegacy before.1.ledger.ledger handle left right bit sent.1), sent.2)) <$>
          (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position scope)
            (PqxdhDeploymentSecrecy.send handle (if bit then right else left))).run (coinNext before)) := by
  have ast : (ledgerImplWith (drawConst bit) cfg.setup.source.crypto codecP serverKid bounds (.inr (.test handle left right))).run before.1.ledger.ledger = (do
      let chosen ← drawConst bit
      let reply ← PqxdhDeploymentSecrecy.send handle (if chosen then right else left)
      pure (reply, firstLegacy before.1.ledger.ledger handle left right chosen reply)) := by
    simp only [ledgerImplWith, admitted, waiting, ↓reduceIte, StateT.run, firstLegacy]
  rw [ast]
  simp only [drawConst, simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map, simulateQ_pure, StateT.run_pure]
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacy_coin cfg rootIndex target world stop direction position scope before]
  simp only [bind_map_left, bind_pure_comp, Functor.map_map]

/-- The complete original first-test callback retains that same real coin, same reached send state and original outer escape cut. -/
theorem record_first_run (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (before : FlatState n source P KemSK) (waiting : before.1.1.ledger.ledger.test = none)
    (admitted : PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)) :
    (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.test handle left right)))).run before =
      (($ᵗ (Fin 2) : ProbComp (Fin 2)) >>= fun _ =>
        firstPost before bit handle left right <$>
          (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position
            (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG (.inr (.test handle left right)) before.1.1))
            (PqxdhDeploymentSecrecy.send handle (if bit then TranscriptAuthParts.absSlice right else TranscriptAuthParts.absSlice left))).run (coinNext before.1)) := by
  rw [record_test_ledger_run,
    legacy_first_fixed_run cfg rootIndex target world stop direction position serverKid bounds _ bit handle _ _ before.1 waiting admitted]
  simp only [map_bind, Functor.map_map]
  rfl

omit primitive in
/-- The stored chosen bit is erased, while the actual first handle/count and both original query choices/reply remain in the kept ledger. -/
theorem first_legacy_view (handle : PqxdhDeploymentInterface.Handle) (left right : Pqxdh.Bytes)
    (leftBit rightBit : Bool) (reply : Option RawCtxSourceSend.Encrypted)
    (leftBefore rightBefore : PqxdhDeploymentSecrecy.Ledger) (same : legacyBitView leftBefore = legacyBitView rightBefore) :
    legacyBitView (firstLegacy leftBefore handle left right leftBit reply) =
      legacyBitView (firstLegacy rightBefore handle left right rightBit reply) := by
  have recorded := legacy_record_view (.test handle left right) reply leftBefore rightBefore same
  have transcript := congrArg (fun viewed => viewed.2.1) recorded
  have fresh := congrArg (fun viewed => viewed.2.2) recorded
  dsimp only [legacyBitView] at transcript fresh
  simp only [firstLegacy, legacyBitView, Option.map_some, transcript, fresh]

omit primitive in
/-- The actual first-test native commit respects the full joint kept state even when its stored chosen bits differ. -/
theorem first_core_view (handle : PqxdhDeploymentInterface.Handle) (left right : Pqxdh.Bytes)
    (leftBit rightBit : Bool) (reply : Option RawCtxSourceSend.Encrypted)
    (leftBefore rightBefore : CoreState n source P KemSK (RandomState × Counts))
    (before : coreProjection direction position leftBefore = coreProjection direction position rightBefore)
    (leftAfter rightAfter : CoreState n source P KemSK (RandomState × Counts))
    (after : coreProjection direction position leftAfter = coreProjection direction position rightAfter) :
    coreProjection direction position (firstCore leftBefore leftBit handle left right (reply, leftAfter)) =
      coreProjection direction position (firstCore rightBefore rightBit handle left right (reply, rightAfter)) := by
  have clients := congrArg Prod.fst before
  change clientView leftBefore.1 = clientView rightBefore.1 at clients
  have ledger := first_legacy_view handle left right leftBit rightBit reply leftBefore.1.ledger.ledger rightBefore.1.ledger.ledger
    (client_legacy_bit_view leftBefore.1 rightBefore.1 clients)
  exact secrecy_post_view direction position (.test handle left right) reply leftBefore rightBefore before _ _ ledger leftAfter rightAfter after

omit primitive in
/-- Same actual send reply and joint post-state determine the complete final first-test projection, including its original escape bit and stored-bit erasure. -/
theorem first_post_view (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (leftBit rightBit : Bool) (reply : Option RawCtxSourceSend.Encrypted)
    (leftBefore rightBefore : FlatState n source P KemSK) (before : piR direction position leftBefore = piR direction position rightBefore)
    (leftAfter rightAfter : CoreState n source P KemSK (RandomState × Counts))
    (after : coreProjection direction position leftAfter = coreProjection direction position rightAfter) :
    Prod.map id (piR direction position) (firstPost leftBefore leftBit handle left right (reply, leftAfter)) =
      Prod.map id (piR direction position) (firstPost rightBefore rightBit handle left right (reply, rightAfter)) := by
  obtain ⟨clients, words, _⟩ := piR_fields direction position leftBefore rightBefore before
  have entering : coreProjection direction position leftBefore.1 = coreProjection direction position rightBefore.1 := Prod.ext clients words
  have reached := first_core_view direction position handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)
    leftBit rightBit reply leftBefore.1 rightBefore.1 entering leftAfter rightAfter after
  have escaped := outer_escape_view direction position (.inl (.inr (.test handle left right))) leftBefore rightBefore before _ _ reached
  have clients := congrArg Prod.fst reached
  have words := congrArg Prod.snd reached
  dsimp only [coreProjection] at clients words
  simp only [firstPost, Prod.map_apply, id_eq, piR, clients, words, escaped]

/-- The original final bad-state mask is applied only after the actual whole first-test callback. -/
noncomputable def firstObserve (before : FlatState n source P KemSK) (bit : Bool)
    (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (sent : Option RawCtxSourceSend.Encrypted × CoreState n source P KemSK (RandomState × Counts)) :=
  maskOut badR (Prod.map id (piR direction position) (firstPost before bit handle left right sent))

/-- The actual public send destination of the original test handle. -/
def handleSendTarget : PqxdhDeploymentInterface.Handle → SendTarget
  | .peer key => .server key
  | .owner owner => .beacon owner

/-- The exact original selected test payload after the actual fixed-bit draw. -/
def testPayload (bit : Bool) (left right : Slice U8) : Pqxdh.Bytes :=
  if bit then TranscriptAuthParts.absSlice right else TranscriptAuthParts.absSlice left

omit primitive in
/-- Original admission supplies the payload-length premise for both selected bit choices. -/
theorem test_payload_length (leftBit rightBit : Bool) (left right : Slice U8)
    (admitted : PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)) :
    (testPayload leftBit left right).length = (testPayload rightBit left right).length := by
  cases leftBit <;> cases rightBit <;> first | rfl | exact admitted.1 | exact admitted.1.symm

/-- The captured scope is computed from the original entering query/client, before the real coin changes history. -/
noncomputable def firstScope (before : StateG CellService.Handle source KemSK)
    (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8) :=
  RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG (.inr (.test handle left right)) before

/-- The original post-coin send is interpreted by the accepted paired compiler with its original deterministic view prefix. -/
noncomputable def firstPairedWork (before : FlatState n source P KemSK) (bit : Bool)
    (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8) : ProbComp (PairedSendResult n source P KemSK) :=
  pairedSend cfg rootIndex target world stop direction position (currentSendView (coinNext before.1).2).parsed
    (handleSendTarget handle) (testPayload bit left right) (currentSendBefore (coinNext before.1).2)

/-- The original final observation of that same paired send keeps the original query scope and original whole-query escape cut. -/
noncomputable def firstPairedObserve (before : FlatState n source P KemSK) (bit : Bool)
    (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8) (result : PairedSendResult n source P KemSK) :=
  firstObserve direction position before bit handle left right
    (pairedSendCore (firstScope before.1.1 handle left right) (handleSendTarget handle) (testPayload bit left right) (coinNext before.1) result)

/-- The complete original first-test masked law is the same real coin followed by that actual paired send and final observation. -/
theorem record_first_paired_run (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (before : FlatState n source P KemSK) (waiting : before.1.1.ledger.ledger.test = none)
    (admitted : PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)) :
    maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.test handle left right)))).run before =
      (($ᵗ (Fin 2) : ProbComp (Fin 2)) >>= fun _ =>
        firstPairedObserve direction position before bit handle left right <$> firstPairedWork cfg rootIndex target world stop direction position before bit handle left right) := by
  rw [record_first_run cfg rootIndex target world stop direction position serverKid bounds bit handle left right before waiting admitted,
    legacy_send_run, send_below_paired]
  let work : ProbComp (Option RawCtxSourceSend.Encrypted × FlatState n source P KemSK) :=
    (($ᵗ (Fin 2) : ProbComp (Fin 2)) >>= fun _ => firstPost before bit handle left right <$>
      pairedSendCore (firstScope before.1.1 handle left right) (handleSendTarget handle) (testPayload bit left right) (coinNext before.1) <$>
        firstPairedWork cfg rootIndex target world stop direction position before bit handle left right)
  change maskOut badR <$> Prod.map id (piR direction position) <$> work = _
  dsimp only [work]
  simp only [map_bind, Functor.map_map]
  rfl

/-- Every actual accepted None fiber of the first paired send is None under the original whole-query bad-state mask, with the original entering cut. -/
theorem first_paired_none (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (before : FlatState n source P KemSK) (waiting : before.1.1.ledger.ledger.test = none)
    (admitted : PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (result : PairedSendResult n source P KemSK)
    (reached : result ∈ support (firstPairedWork cfg rootIndex target world stop direction position before bit handle left right))
    (missing : maskStampedOutcome (pairedSendView direction position result) = none) :
    firstPairedObserve direction position before bit handle left right result = none := by
  let query : (AdversarySpec source KemSK).Domain := .inl (.inr (.test handle left right))
  let sent := pairedSendCore (firstScope before.1.1 handle left right) (handleSendTarget handle)
    (testPayload bit left right) (coinNext before.1) result
  let after := firstCore before.1 bit handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right) sent
  have raised := paired_mask_none_known direction position result missing
  have first : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.first
      ((coinNext before.1).1, currentSendBefore (coinNext before.1).2) = true := by
    simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.first,
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coinNext,
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coinClientNext, waiting, Option.isNone_none]
  have triggered : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger query
      ((coinNext before.1).1, currentSendBefore (coinNext before.1).2) = true := by
    change decide (PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)) = true
    simpa using admitted
  have known := paired_known_escape cfg rootIndex target world stop direction position (currentSendView (coinNext before.1).2).parsed
    (handleSendTarget handle) (testPayload bit left right) (currentSendBefore (coinNext before.1).2) query (coinNext before.1).1 after.1
    first triggered result reached raised
  have escaped : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query before.1 after = true :=
    (core_escape_coin_cut query before.1 after).trans ((core_escape_read_cut query (coinNext before.1) after).trans known)
  have actualEscape : (before.2 || RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query before.1 after) = true := by
    simp only [escaped, Bool.or_true]
  have bad : badR (piR direction position (after, before.2 || RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query before.1 after)) :=
    (bad_factors direction position _).2 (Or.inr (Or.inl actualEscape))
  change maskOut badR (sent.1, piR direction position (after, before.2 || RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query before.1 after)) = none
  simp only [maskOut, bad, ↓reduceIte]

include primitive cfg rootIndex target world stop in
/-- Actual retained paired fibers give the same entire final first-test observation across both stored bit choices and projection-equal entering states. -/
theorem first_paired_some (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (leftBit rightBit : Bool) (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (leftBefore rightBefore : FlatState n source P KemSK) (before : piR direction position leftBefore = piR direction position rightBefore)
    (leftResult rightResult : PairedSendResult n source P KemSK)
    (view : ViewType (pairedSendView (n := n) (source := source) (P := P) (KemSK := KemSK) direction position))
    (leftGiven : maskStampedOutcome (pairedSendView direction position leftResult) = some view)
    (rightGiven : maskStampedOutcome (pairedSendView direction position rightResult) = some view) :
    firstPairedObserve direction position leftBefore leftBit handle left right leftResult =
      firstPairedObserve direction position rightBefore rightBit handle left right rightResult := by
  obtain ⟨clients, words, _⟩ := piR_fields direction position leftBefore rightBefore before
  have entering : coreProjection direction position leftBefore.1 = coreProjection direction position rightBefore.1 := Prod.ext clients words
  let leftCoin := coinNext leftBefore.1
  let rightCoin := coinNext rightBefore.1
  have coins := coin_next_projection direction position leftBefore.1 rightBefore.1 entering
  have coinClients := congrArg Prod.fst coins
  have coinWords := congrArg Prod.snd coins
  change clientView leftCoin.1 = clientView rightCoin.1 at coinClients
  change wordProjection direction position leftCoin.2 = wordProjection direction position rightCoin.2 at coinWords
  have scopes : firstScope leftBefore.1.1 handle left right = firstScope rightBefore.1.1 handle left right :=
    scope_view (.inr (.test handle left right)) leftBefore.1.1 rightBefore.1.1 clients
  have views := (current_send_view_congr cfg rootIndex target world stop direction position hcell leftCoin.2 rightCoin.2 coinWords).1
  have kept := paired_some_projection direction position leftResult rightResult view leftGiven rightGiven
  have replyObs := congrArg Prod.fst kept
  have lower := congrArg Prod.snd kept
  have replies := congrArg Prod.fst replyObs
  have observations := congrArg Prod.snd replyObs
  have sentProjection : coreProjection direction position
      (pairedSendCore (firstScope leftBefore.1.1 handle left right) (handleSendTarget handle) (testPayload leftBit left right) leftCoin leftResult).2 =
      coreProjection direction position
        (pairedSendCore (firstScope rightBefore.1.1 handle left right) (handleSendTarget handle) (testPayload rightBit left right) rightCoin rightResult).2 := by
    dsimp only [pairedSendCore, coreProjection]
    apply Prod.ext
    · rw [← scopes, ← views, ← replies, ← observations]
      exact send_after_payload_view (firstScope leftBefore.1.1 handle left right) (handleSendTarget handle)
        (testPayload leftBit left right) (testPayload rightBit left right) leftResult.1.1.1 leftResult.1.1.2
        (currentSendView leftCoin.2) leftCoin.1 rightCoin.1 coinClients
    · exact lower
  change maskOut badR (Prod.map id (piR direction position) (firstPost leftBefore leftBit handle left right
      (leftResult.1.1.1, (pairedSendCore (firstScope leftBefore.1.1 handle left right) (handleSendTarget handle) (testPayload leftBit left right) leftCoin leftResult).2))) =
    maskOut badR (Prod.map id (piR direction position) (firstPost rightBefore rightBit handle left right
      (rightResult.1.1.1, (pairedSendCore (firstScope rightBefore.1.1 handle left right) (handleSendTarget handle) (testPayload rightBit left right) rightCoin rightResult).2)))
  rw [← replies]
  exact congrArg (maskOut badR) (first_post_view direction position handle left right leftBit rightBit leftResult.1.1.1
    leftBefore rightBefore before _ _ sentProjection)

/-- The accepted paired payload law composes with the original whole first callback: supported None fibers are bad, and retained fibers keep the same complete observation. -/
theorem first_paired_congr (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (leftBit rightBit : Bool) (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (leftBefore rightBefore : FlatState n source P KemSK) (before : piR direction position leftBefore = piR direction position rightBefore)
    (leftWaiting : leftBefore.1.1.ledger.ledger.test = none) (rightWaiting : rightBefore.1.1.ledger.ledger.test = none)
    (admitted : PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)) :
    firstPairedObserve direction position leftBefore leftBit handle left right <$>
        firstPairedWork cfg rootIndex target world stop direction position leftBefore leftBit handle left right =ᵈ
      firstPairedObserve direction position rightBefore rightBit handle left right <$>
        firstPairedWork cfg rootIndex target world stop direction position rightBefore rightBit handle left right := by
  obtain ⟨clients, words, _⟩ := piR_fields direction position leftBefore rightBefore before
  have entering : coreProjection direction position leftBefore.1 = coreProjection direction position rightBefore.1 := Prod.ext clients words
  have coins := coin_next_projection direction position leftBefore.1 rightBefore.1 entering
  have coinWords := congrArg Prod.snd coins
  change wordProjection direction position (coinNext leftBefore.1).2 = wordProjection direction position (coinNext rightBefore.1).2 at coinWords
  have views := current_send_view_congr cfg rootIndex target world stop direction position hcell
    (coinNext leftBefore.1).2 (coinNext rightBefore.1).2 coinWords
  have payload := test_payload_length leftBit rightBit left right admitted
  have common := paired_send_step cfg rootIndex target world stop direction position hcell
    (currentSendView (coinNext leftBefore.1).2).parsed (handleSendTarget handle)
    (testPayload leftBit left right) (testPayload rightBit left right) payload
    (currentSendBefore (coinNext leftBefore.1).2) (currentSendBefore (coinNext rightBefore.1).2) views.2
  have paired : maskStampedOutcome <$> pairedSendView direction position <$>
        firstPairedWork cfg rootIndex target world stop direction position leftBefore leftBit handle left right =ᵈ
      maskStampedOutcome <$> pairedSendView direction position <$>
        firstPairedWork cfg rootIndex target world stop direction position rightBefore rightBit handle left right := by
    dsimp only [firstPairedWork]
    rw [← views.1]
    exact common
  apply masked_fiber_map_congr _ _
    (fun result => maskStampedOutcome (pairedSendView direction position result))
    (fun result => maskStampedOutcome (pairedSendView direction position result)) _ _
    (by simpa only [Functor.map_map] using paired)
  · intro result reached missing
    exact first_paired_none cfg rootIndex target world stop direction position leftBit handle left right leftBefore leftWaiting admitted result reached missing
  · intro result reached missing
    exact first_paired_none cfg rootIndex target world stop direction position rightBit handle left right rightBefore rightWaiting admitted result reached missing
  · intro leftResult _ rightResult _ view leftGiven rightGiven
    exact first_paired_some cfg rootIndex target world stop direction position hcell leftBit rightBit handle left right
      leftBefore rightBefore before leftResult rightResult view leftGiven rightGiven

/-- The complete original first admitted test has the same final masked joint law from projection-equal states, for any two fixed bits; the real coin remains in both runs. -/
theorem first_test_compare (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (leftBit rightBit : Bool) (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (leftBefore rightBefore : FlatState n source P KemSK) (before : piR direction position leftBefore = piR direction position rightBefore)
    (leftWaiting : leftBefore.1.1.ledger.ledger.test = none) (rightWaiting : rightBefore.1.1.ledger.ledger.test = none)
    (admitted : PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)) :
    maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds leftBit (.inl (.inr (.test handle left right)))).run leftBefore =ᵈ
      maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds rightBit (.inl (.inr (.test handle left right)))).run rightBefore := by
  rw [record_first_paired_run cfg rootIndex target world stop direction position serverKid bounds leftBit handle left right leftBefore leftWaiting admitted,
    record_first_paired_run cfg rootIndex target world stop direction position serverKid bounds rightBit handle left right rightBefore rightWaiting admitted]
  apply EvalDistEq.bind_right ($ᵗ (Fin 2) : ProbComp (Fin 2))
  intro value
  exact first_paired_congr cfg rootIndex target world stop direction position hcell leftBit rightBit handle left right
    leftBefore rightBefore before leftWaiting rightWaiting admitted

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.firstLegacy' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.firstLegacy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.firstCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.firstCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.firstPost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.firstPost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_first_fixed_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_first_fixed_run
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_first_fixed_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.firstLegacy,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacy_coin]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_first_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_first_run
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_first_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_test_ledger_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_first_fixed_run]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_legacy_view' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_legacy_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_core_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_core_view
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_core_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_legacy_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.secrecy_post_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_post_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_post_view
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_post_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_core_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.outer_escape_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.firstObserve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.firstObserve

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.handleSendTarget' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.handleSendTarget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.testPayload' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.testPayload

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_payload_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_payload_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.firstScope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.firstScope

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.firstPairedWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.firstPairedWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.firstPairedObserve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.firstPairedObserve

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_first_paired_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_first_paired_run
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_first_paired_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_first_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_send_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_below_paired]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_paired_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_paired_none
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_paired_none includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_mask_none_known,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_known_escape,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_escape_coin_cut,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_escape_read_cut,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.bad_factors]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_paired_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_paired_some
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_paired_some includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_some_projection,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_after_payload_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_post_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_paired_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_paired_congr
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_paired_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_send_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.masked_fiber_map_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_paired_none,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_paired_some]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_test_compare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_test_compare
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_test_compare includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_first_paired_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_paired_congr]
