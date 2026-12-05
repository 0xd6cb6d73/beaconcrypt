-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealStepsOrdinary
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealStepsFresh
/-! The original secrecy callback commits its returned ledger into the same reached client. Fresh messages remain sampled jointly with the full lower state before their original send, and only the private stored test bit is erased by the approved projection. -/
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

omit primitive in
/-- Interpreting a return map retains the actual reached state of the complete original computation. -/
theorem interpreted_map_run {L A B T : Type} {spec : OracleSpec L}
    (implementation : QueryImpl spec (StateT T ProbComp)) (f : A → B)
    (work : OracleComp spec A) (before : T) :
    (simulateQ implementation (f <$> work)).run before =
      (fun result => (f result.1, result.2)) <$> (simulateQ implementation work).run before := by
  rw [simulateQ_map, StateT.run_map]

omit primitive in
/-- Applying the original stateful bind retains the exact intermediate reply and reached state. -/
theorem interpreted_bind_apply {T A B : Type} (work : StateT T ProbComp A)
    (next : A → StateT T ProbComp B) (before : T) :
    (work >>= next) before = (do let actual ← work before; next actual.1 actual.2) := rfl

omit primitive in
/-- Applying an original pure stateful return retains its actual state. -/
theorem interpreted_pure_apply {T A : Type} (value : A) (before : T) :
    (pure value : StateT T ProbComp A) before = pure (value, before) := rfl

/-- The actual outer native and legacy ledger commit retains the freshly reached private client and lower state. -/
def secrecyPost (before : CoreState n source P KemSK (RandomState × Counts))
    (query : PqxdhDeploymentInterface.Secrecy)
    (result : (Option RawCtxSourceSend.Encrypted × PqxdhDeploymentSecrecy.Ledger) ×
      CoreState n source P KemSK (RandomState × Counts)) :
    Option RawCtxSourceSend.Encrypted × CoreState n source P KemSK (RandomState × Counts) :=
  (result.1.1, ({result.2.1 with ledger := ⟨result.1.2,
    before.1.ledger.transcript ++ [⟨.inr query, result.1.1⟩]⟩}, result.2.2))

/-- Every original secrecy query has its exact original legacy interpretation and same-current-state native ledger rejoin. -/
theorem inner_secrecy_run (draw : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (query : RegistrationNativePlatformPublicAdapterInterface.Secrecy)
    (before : CoreState n source P KemSK (RandomState × Counts)) :
    (innerFlat cfg rootIndex target world stop direction position draw serverKid bounds (.inl (.inr query))).run before =
      secrecyPost before (RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy query) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position
          (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG (.inr query) before.1))
          ((ledgerImplWith draw cfg.setup.source.crypto codecP serverKid bounds
            (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy query))).run before.1.ledger.ledger)).run before := by
  change (stack (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith draw
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto serverKid bounds)
    (countedWord cfg rootIndex target world stop direction position) (.inr query)).run before = _
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.secrecy_run]
  exact (congrArg (fun work => (fun result :
      (Option RawCtxSourceSend.Encrypted × RegistrationNativeLedger.State) ×
        CoreState n source P KemSK (RandomState × Counts) =>
      (result.1.1, ({result.2.1 with ledger := result.1.2}, result.2.2))) <$> work)
    (interpreted_map_run (stack
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
        (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG (.inr query) before.1))
      (countedWord cfg rootIndex target world stop direction position))
      (fun result : Option RawCtxSourceSend.Encrypted × PqxdhDeploymentSecrecy.Ledger =>
        (result.1, RegistrationNativeLedger.State.mk result.2
          (before.1.ledger.transcript ++ [⟨.inr (RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy query), result.1⟩])))
      (simulateQ (RegistrationNativePlatformPublicAdapterLedgerCompile.lower ∘ₛ RegistrationNativeLedger.legacyLift)
        ((ledgerImplWith draw cfg.setup.source.crypto codecP serverKid bounds
          (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy query))).run before.1.ledger.ledger)) before)).trans (by
    rw [Functor.map_map, ← QueryImpl.simulateQ_compose])

/-- The approved legacy-ledger view keeps public transcript, first/count and fresh messages, and erases only the stored bit. -/
def legacyBitView (ledger : PqxdhDeploymentSecrecy.Ledger) :=
  (ledger.test.map (fun session => (session.first, session.count)),
    ledger.transcript.map (PqxdhDeploymentInterface.Entry.view .P), ledger.fresh)

omit primitive in
/-- The complete kept client determines this bit-erased legacy view of its actual ledger. -/
theorem client_legacy_bit_view (left right : StateG CellService.Handle source KemSK)
    (same : clientView left = clientView right) : legacyBitView left.ledger.ledger = legacyBitView right.ledger.ledger := by
  obtain ⟨_, tests, _, transcript, fresh, _, _, _⟩ := client_fields left right same
  change left.ledger.ledger.transcript.map (PqxdhDeploymentInterface.Entry.view .P) =
    right.ledger.ledger.transcript.map (PqxdhDeploymentInterface.Entry.view .P) at transcript
  simp only [legacyBitView, tests, transcript, fresh]

omit primitive in
/-- A same-reply original secrecy commit respects both old public transcript views and the complete reached client/lower view. -/
theorem secrecy_post_view (query : PqxdhDeploymentInterface.Secrecy)
    (reply : Option RawCtxSourceSend.Encrypted)
    (leftBefore rightBefore : CoreState n source P KemSK (RandomState × Counts))
    (before : coreProjection direction position leftBefore = coreProjection direction position rightBefore)
    (leftLegacy rightLegacy : PqxdhDeploymentSecrecy.Ledger)
    (legacy : legacyBitView leftLegacy = legacyBitView rightLegacy)
    (left right : CoreState n source P KemSK (RandomState × Counts))
    (same : coreProjection direction position left = coreProjection direction position right) :
    coreProjection direction position (secrecyPost leftBefore query ((reply, leftLegacy), left)).2 =
      coreProjection direction position (secrecyPost rightBefore query ((reply, rightLegacy), right)).2 := by
  have entering := congrArg Prod.fst before
  have current := congrArg Prod.fst same
  have lower := congrArg Prod.snd same
  change clientView leftBefore.1 = clientView rightBefore.1 at entering
  change clientView left.1 = clientView right.1 at current
  change wordProjection direction position left.2 = wordProjection direction position right.2 at lower
  have native := (client_fields leftBefore.1 rightBefore.1 entering).2.2.1
  obtain ⟨flag, _, _, _, _, roots, snapshots, history⟩ := client_fields left.1 right.1 current
  have tests := congrArg Prod.fst legacy
  have transcript := congrArg (fun viewed => viewed.2.1) legacy
  have fresh := congrArg (fun viewed => viewed.2.2) legacy
  change leftLegacy.test.map (fun session => (session.first, session.count)) =
    rightLegacy.test.map (fun session => (session.first, session.count)) at tests
  change leftLegacy.transcript.map (PqxdhDeploymentInterface.Entry.view .P) =
    rightLegacy.transcript.map (PqxdhDeploymentInterface.Entry.view .P) at transcript
  change leftLegacy.fresh = rightLegacy.fresh at fresh
  simp only [coreProjection, secrecyPost, clientView, flag, tests, transcript, fresh, roots, snapshots, history,
    List.map_append, native, lower]

/-- The original successful fresh callback records the actual sampled message and same optional encrypted reply. -/
def freshLegacy (before : PqxdhDeploymentSecrecy.Ledger) (handle : PqxdhDeploymentInterface.Handle)
    (length : Nat) (message : Pqxdh.Bytes) (reply : Option RawCtxSourceSend.Encrypted) : PqxdhDeploymentSecrecy.Ledger :=
  {before.record (.inr (.fresh handle length)) reply with fresh := before.fresh ++ [⟨handle, message, reply⟩]}

omit primitive in
/-- Recording the same sampled message and encrypted reply preserves the approved bit-erased ledger view. -/
theorem fresh_legacy_view (handle : PqxdhDeploymentInterface.Handle) (length : Nat)
    (message : Pqxdh.Bytes) (reply : Option RawCtxSourceSend.Encrypted)
    (left right : PqxdhDeploymentSecrecy.Ledger) (same : legacyBitView left = legacyBitView right) :
    legacyBitView (freshLegacy left handle length message reply) = legacyBitView (freshLegacy right handle length message reply) := by
  have tests := congrArg Prod.fst same
  have transcript := congrArg (fun viewed => viewed.2.1) same
  have fresh := congrArg (fun viewed => viewed.2.2) same
  change left.test.map (fun session => (session.first, session.count)) =
    right.test.map (fun session => (session.first, session.count)) at tests
  change left.transcript.map (PqxdhDeploymentInterface.Entry.view .P) =
    right.transcript.map (PqxdhDeploymentInterface.Entry.view .P) at transcript
  change left.fresh = right.fresh at fresh
  simp only [freshLegacy, PqxdhDeploymentSecrecy.Ledger.record, legacyBitView, tests, transcript, fresh, List.map_append]

/-- A fresh query retains the original native/legacy callback and never raises the first-test escape condition. -/
theorem record_fresh_ledger_run (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (length : Nat)
    (before : FlatState n source P KemSK) :
    (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.fresh handle length)))).run before =
      (fun result => (result.1, (result.2, before.2))) <$>
        secrecyPost before.1 (.fresh handle length) <$>
          (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position none)
            ((ledgerImplWith (drawConst bit) cfg.setup.source.crypto codecP serverKid bounds (.inr (.fresh handle length))).run before.1.1.ledger.ledger)).run before.1 := by
  change (fun actual => (actual.1, (actual.2, before.2 ||
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape (.inl (.inr (.fresh handle length))) before.1 actual.2))) <$>
      (innerFlat cfg rootIndex target world stop direction position (drawConst bit) serverKid bounds (.inl (.inr (.fresh handle length)))).run before.1 = _
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeStep,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger, Bool.and_false, Bool.false_and, Bool.or_false]
  rw [inner_secrecy_run]
  rfl

/-- The original admitted fresh query samples, sends and commits into its same reached state; no success or representability condition is added. -/
theorem record_fresh_in_bounds_run (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (length : Nat)
    (allowed : bounds.min ≤ length ∧ length ≤ bounds.max) (before : FlatState n source P KemSK) :
    (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.fresh handle length)))).run before = (do
      let sampled ← (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position none)
        (PqxdhDeploymentSecrecy.uniformBytes length)).run before.1
      let sent ← (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position none)
        (PqxdhDeploymentSecrecy.send handle sampled.1)).run sampled.2
      pure (sent.1, ((secrecyPost before.1 (.fresh handle length)
        ((sent.1, freshLegacy before.1.1.ledger.ledger handle length sampled.1 sent.1), sent.2)).2, before.2))) := by
  rw [record_fresh_ledger_run]
  simp only [ledgerImplWith, allowed, and_self, ↓reduceIte, StateT.run]
  simp only [simulateQ_bind, simulateQ_pure, interpreted_bind_apply, interpreted_pure_apply, map_bind, map_pure]
  rfl

/-- An original out-of-bounds fresh request only records its refused reply and retains the actual entering lower state. -/
theorem record_fresh_out_of_bounds_run (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (length : Nat)
    (refused : ¬(bounds.min ≤ length ∧ length ≤ bounds.max)) (before : FlatState n source P KemSK) :
    (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.fresh handle length)))).run before =
      pure (none, ((secrecyPost before.1 (.fresh handle length)
        ((none, before.1.1.ledger.ledger.record (.inr (.fresh handle length)) none), before.1)).2, before.2)) := by
  rw [record_fresh_ledger_run]
  simp only [ledgerImplWith, refused, ↓reduceIte, StateT.run, simulateQ_pure]
  simp only [interpreted_pure_apply, map_pure]
  rfl

omit primitive in
/-- An original same-reply secrecy transcript append keeps the bit-erased ledger view even for a refused query. -/
theorem legacy_record_view (query : PqxdhDeploymentInterface.Secrecy)
    (reply : Option RawCtxSourceSend.Encrypted) (left right : PqxdhDeploymentSecrecy.Ledger)
    (same : legacyBitView left = legacyBitView right) :
    legacyBitView (left.record (.inr query) reply) = legacyBitView (right.record (.inr query) reply) := by
  have tests := congrArg Prod.fst same
  have transcript := congrArg (fun viewed => viewed.2.1) same
  have fresh := congrArg (fun viewed => viewed.2.2) same
  change left.test.map (fun session => (session.first, session.count)) =
    right.test.map (fun session => (session.first, session.count)) at tests
  change left.transcript.map (PqxdhDeploymentInterface.Entry.view .P) =
    right.transcript.map (PqxdhDeploymentInterface.Entry.view .P) at transcript
  change left.fresh = right.fresh at fresh
  simp only [PqxdhDeploymentSecrecy.Ledger.record, legacyBitView, tests, transcript, fresh, List.map_append]

/-- The approved final fresh observation retains the sampled message's actual send reply and complete reached state. -/
def freshResultOut (before : FlatState n source P KemSK) (handle : PqxdhDeploymentInterface.Handle)
    (length : Nat) (message : Pqxdh.Bytes)
    (sent : Option RawCtxSourceSend.Encrypted × CoreState n source P KemSK (RandomState × Counts)) :=
  (sent.1, piR direction position ((secrecyPost before.1 (.fresh handle length)
    ((sent.1, freshLegacy before.1.1.ledger.ledger handle length message sent.1), sent.2)).2, before.2))

omit primitive in
/-- Same actual sampled message, send reply and reached core view determine the entire fresh observation, without reading the stored bit. -/
theorem fresh_result_out_view (handle : PqxdhDeploymentInterface.Handle) (length : Nat) (message : Pqxdh.Bytes)
    (reply : Option RawCtxSourceSend.Encrypted) (leftBefore rightBefore : FlatState n source P KemSK)
    (before : piR direction position leftBefore = piR direction position rightBefore)
    (left right : CoreState n source P KemSK (RandomState × Counts))
    (same : coreProjection direction position left = coreProjection direction position right) :
    freshResultOut direction position leftBefore handle length message (reply, left) =
      freshResultOut direction position rightBefore handle length message (reply, right) := by
  obtain ⟨clients, lowers, escapes⟩ := piR_fields direction position leftBefore rightBefore before
  have entering : coreProjection direction position leftBefore.1 = coreProjection direction position rightBefore.1 :=
    Prod.ext clients lowers
  have legacy := fresh_legacy_view handle length message reply leftBefore.1.1.ledger.ledger rightBefore.1.1.ledger.ledger
    (client_legacy_bit_view leftBefore.1.1 rightBefore.1.1 clients)
  have after := secrecy_post_view direction position (.fresh handle length) reply leftBefore.1 rightBefore.1 entering
    _ _ legacy left right same
  have afterClients := congrArg Prod.fst after
  have afterLowers := congrArg Prod.snd after
  dsimp only [coreProjection] at afterClients afterLowers
  simp only [freshResultOut, piR, afterClients, afterLowers, escapes]

/-- A bounded original fresh query keeps the jointly sampled message, full optional send reply and projected reached state. -/
theorem fresh_in_bounds_congr (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (length : Nat)
    (allowed : bounds.min ≤ length ∧ length ≤ bounds.max)
    (left right : FlatState n source P KemSK) (same : piR direction position left = piR direction position right) :
    Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.fresh handle length)))).run left =ᵈ
      Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.fresh handle length)))).run right := by
  obtain ⟨clients, lowers, _⟩ := piR_fields direction position left right same
  have entering : coreProjection direction position left.1 = coreProjection direction position right.1 := Prod.ext clients lowers
  rw [record_fresh_in_bounds_run cfg rootIndex target world stop direction position serverKid bounds bit handle length allowed left,
    record_fresh_in_bounds_run cfg rootIndex target world stop direction position serverKid bounds bit handle length allowed right]
  simp only [map_bind, bind_pure_comp]
  simp only [Functor.map_map]
  change ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position none)
    (PqxdhDeploymentSecrecy.uniformBytes length)).run left.1 >>= fun sampled =>
      freshResultOut direction position left handle length sampled.1 <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position none)
          (PqxdhDeploymentSecrecy.send handle sampled.1)).run sampled.2) =ᵈ
    ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position none)
    (PqxdhDeploymentSecrecy.uniformBytes length)).run right.1 >>= fun sampled =>
      freshResultOut direction position right handle length sampled.1 <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position none)
          (PqxdhDeploymentSecrecy.send handle sampled.1)).run sampled.2)
  have sampled := uniform_message_view cfg rootIndex target world stop direction position none length left.1 right.1 entering
  apply fiber_bind_congr _ _ (Prod.map id (coreProjection direction position)) (Prod.map id (coreProjection direction position))
    _ _ (pure (none, piR direction position left)) (sampled ▸ EvalDistEq.rfl)
  rintro ⟨leftMessage, leftState⟩ _ ⟨rightMessage, rightState⟩ _ equal
  have messages := congrArg Prod.fst equal
  have states := congrArg Prod.snd equal
  change leftMessage = rightMessage at messages
  change coreProjection direction position leftState = coreProjection direction position rightState at states
  cases messages
  have sent := legacy_send_view cfg rootIndex target world stop direction position hcell none handle leftMessage leftState rightState states
  apply fiber_map_congr _ _ (Prod.map id (coreProjection direction position)) (Prod.map id (coreProjection direction position))
    _ _ (none, piR direction position left) sent
  rintro ⟨leftReply, leftAfter⟩ _ ⟨rightReply, rightAfter⟩ _ equal
  have replies := congrArg Prod.fst equal
  have states := congrArg Prod.snd equal
  change leftReply = rightReply at replies
  change coreProjection direction position leftAfter = coreProjection direction position rightAfter at states
  cases replies
  exact fresh_result_out_view direction position handle length leftMessage leftReply left right same leftAfter rightAfter states

omit primitive in
/-- The entire original secrecy commit, including reply and outer escape, factors through the approved joint views. -/
theorem secrecy_post_piR (query : PqxdhDeploymentInterface.Secrecy)
    (reply : Option RawCtxSourceSend.Encrypted) (leftBefore rightBefore : FlatState n source P KemSK)
    (before : piR direction position leftBefore = piR direction position rightBefore)
    (leftLegacy rightLegacy : PqxdhDeploymentSecrecy.Ledger) (legacy : legacyBitView leftLegacy = legacyBitView rightLegacy)
    (left right : CoreState n source P KemSK (RandomState × Counts))
    (same : coreProjection direction position left = coreProjection direction position right) :
    (reply, piR direction position ((secrecyPost leftBefore.1 query ((reply, leftLegacy), left)).2, leftBefore.2)) =
      (reply, piR direction position ((secrecyPost rightBefore.1 query ((reply, rightLegacy), right)).2, rightBefore.2)) := by
  obtain ⟨clients, lowers, escapes⟩ := piR_fields direction position leftBefore rightBefore before
  have entering : coreProjection direction position leftBefore.1 = coreProjection direction position rightBefore.1 :=
    Prod.ext clients lowers
  have after := secrecy_post_view direction position query reply leftBefore.1 rightBefore.1 entering leftLegacy rightLegacy legacy left right same
  have afterClients := congrArg Prod.fst after
  have afterLowers := congrArg Prod.snd after
  dsimp only [coreProjection] at afterClients afterLowers
  simp only [piR, afterClients, afterLowers, escapes]

/-- An original out-of-bounds fresh refusal keeps the full projected result, with neither sampling nor send required. -/
theorem fresh_out_of_bounds_congr (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (length : Nat)
    (refused : ¬(bounds.min ≤ length ∧ length ≤ bounds.max))
    (left right : FlatState n source P KemSK) (same : piR direction position left = piR direction position right) :
    Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.fresh handle length)))).run left =ᵈ
      Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.fresh handle length)))).run right := by
  obtain ⟨clients, lowers, _⟩ := piR_fields direction position left right same
  have entering : coreProjection direction position left.1 = coreProjection direction position right.1 := Prod.ext clients lowers
  have legacy := legacy_record_view (.fresh handle length) none left.1.1.ledger.ledger right.1.1.ledger.ledger
    (client_legacy_bit_view left.1.1 right.1.1 clients)
  have after := secrecy_post_piR direction position (.fresh handle length) none left right same _ _ legacy left.1 right.1 entering
  rw [record_fresh_out_of_bounds_run cfg rootIndex target world stop direction position serverKid bounds bit handle length refused left,
    record_fresh_out_of_bounds_run cfg rootIndex target world stop direction position serverKid bounds bit handle length refused right]
  apply RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.eq_dist
  exact congrArg (fun result => (pure result : ProbComp _)) after

/-- Every original fresh query keeps its full joint reply and projected reached state; sampling and every original refusal are retained. -/
theorem fresh_congr (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (length : Nat)
    (left right : FlatState n source P KemSK) (same : piR direction position left = piR direction position right) :
    Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.fresh handle length)))).run left =ᵈ
      Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.fresh handle length)))).run right := by
  by_cases allowed : bounds.min ≤ length ∧ length ≤ bounds.max
  · exact fresh_in_bounds_congr cfg rootIndex target world stop direction position serverKid bounds hcell bit handle length allowed left right same
  · exact fresh_out_of_bounds_congr cfg rootIndex target world stop direction position serverKid bounds bit handle length allowed left right same

/-- The whole unchanged fresh query also respects the original final bad-state mask, from every projection-equal entering state. -/
theorem fresh_masked_congr (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (length : Nat)
    (left right : FlatState n source P KemSK) (same : piR direction position left = piR direction position right) :
    maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.fresh handle length)))).run left =ᵈ
      maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.fresh handle length)))).run right :=
  (fresh_congr cfg rootIndex target world stop direction position serverKid bounds hcell bit handle length left right same).map (maskOut badR)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.interpreted_map_run' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.interpreted_map_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.interpreted_bind_apply' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.interpreted_bind_apply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.interpreted_pure_apply' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.interpreted_pure_apply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.secrecyPost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.secrecyPost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.inner_secrecy_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.inner_secrecy_run
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.inner_secrecy_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.secrecy_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.interpreted_map_run]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacyBitView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacyBitView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_legacy_bit_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_legacy_bit_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.secrecy_post_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.secrecy_post_view
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.secrecy_post_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_fields]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.freshLegacy' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.freshLegacy
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_legacy_view' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_legacy_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_fresh_ledger_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_fresh_ledger_run
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_fresh_ledger_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.inner_secrecy_run]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_fresh_in_bounds_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_fresh_in_bounds_run
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_fresh_in_bounds_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_fresh_ledger_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_fresh_out_of_bounds_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_fresh_out_of_bounds_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_record_view' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_record_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.freshResultOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.freshResultOut
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_result_out_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_result_out_view
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_result_out_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.secrecy_post_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_legacy_view]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_in_bounds_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_in_bounds_congr
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_in_bounds_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.uniform_message_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_send_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fiber_bind_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fiber_map_congr]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.secrecy_post_piR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.secrecy_post_piR
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.secrecy_post_piR includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.secrecy_post_view]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_out_of_bounds_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_out_of_bounds_congr
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_out_of_bounds_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_fresh_out_of_bounds_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_record_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.secrecy_post_piR]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_congr
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_in_bounds_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_out_of_bounds_congr]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_masked_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_masked_congr
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_masked_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_congr]
