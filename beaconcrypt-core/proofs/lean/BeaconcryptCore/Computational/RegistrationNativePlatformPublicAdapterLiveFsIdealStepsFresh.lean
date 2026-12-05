-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealStepsCore
/-! Fresh-message sampling keeps the original uniform byte queries and every actual reached state. Coin accounting and current masks commute with the approved projection, so adaptive byte sampling can be compared jointly before the original send and ledger commit. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG VQuery VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (CoreState wordWith)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin (coinWordNext coinClientNext coinNext)
open RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The extra uniform accounting is masked at the original boundary while the actual coin charge remains. -/
theorem coin_word_next_exact (before : State n source P KemSK) :
    coinWordNext before = maskCurrentSlotState (chargeSlotKind .coin before) := by
  rfl

/-- The actual next Word view is exactly its original current-mask and coin-charge update at every site. -/
theorem coin_word_view (direction : Direction) (position : Nat) (before : State n source P KemSK) :
    slotView direction position (coinWordNext before) =
      maskViewedSlot (source := source) (chargeViewedSlotKind (source := source) .coin (slotView direction position before)) := by
  rw [coin_word_next_exact, slotView_mask_current, slotView_charge_kind]

/-- A real low coin retains the kept client and performs only the same original history tick. -/
theorem coin_client_view (left right : StateG CellService.Handle source KemSK) (same : clientView left = clientView right) :
    clientView (coinClientNext left) = clientView (coinClientNext right) := by
  obtain ⟨flag, tests, native, legacy, fresh, roots, snapshots, history⟩ := client_fields left right same
  change left.ledger.ledger.transcript.map (PqxdhDeploymentInterface.Entry.view .P) =
    right.ledger.ledger.transcript.map (PqxdhDeploymentInterface.Entry.view .P) at legacy
  simp only [coinClientNext, clientView, flag, tests, native, legacy, fresh, roots, snapshots, history]

/-- The full below-ledger projection keeps the actual client, Word, Known, receive and count coordinates jointly. -/
def coreProjection (direction : Direction) (position : Nat)
    (before : CoreState n source P KemSK (RandomState × Counts)) :=
  (clientView before.1, wordProjection direction position before.2)

/-- Coin Word accounting changes only the projected current mask and coin bill, keeping every lower coordinate. -/
theorem coin_word_projection (direction : Direction) (position : Nat)
    (before : State n source P KemSK × (Nat × (RandomState × Counts))) :
    wordProjection direction position (coinWordNext (afterRead before.1), before.2) =
      (maskViewedSlot (source := source) (chargeViewedSlotKind (source := source) .coin (maskViewedSlot (source := source) (wordProjection direction position before).1)),
        (wordProjection direction position before).2) := by
  simp only [wordProjection, stampedStateProjection, coin_word_view]
  rw [show slotView direction position (afterRead before.1) = maskViewedSlot (source := source) (slotView direction position before.1) from
    slotView_mask_current direction position before.1]

/-- Every actual next coin state respects the complete joint record projection, independently of the sampled answer. -/
theorem coin_next_projection (direction : Direction) (position : Nat)
    (left right : CoreState n source P KemSK (RandomState × Counts))
    (same : coreProjection direction position left = coreProjection direction position right) :
    coreProjection direction position (coinNext left) = coreProjection direction position (coinNext right) := by
  have clients := coin_client_view left.1 right.1 (congrArg Prod.fst same)
  have words := congrArg Prod.snd same
  dsimp only [coreProjection, coinNext]
  apply Prod.ext
  · exact clients
  · rw [coin_word_projection direction position left.2, coin_word_projection direction position right.2]
    exact congrArg (fun viewed : ViewType (wordProjection (n := n) (source := source) (P := P) (KemSK := KemSK) direction position) =>
      (maskViewedSlot (source := source) (chargeViewedSlotKind (source := source) .coin (maskViewedSlot viewed.1)), viewed.2)) words

section Sampling
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
variable {E J : Type} {base : OracleSpec J} [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : Session budget) (world : CellService.World) (stop : Direction → Nat)
variable (direction : Direction) (position : Nat)

/-- Restrict the original below-ledger runtime to its unchanged uniform-coin queries. -/
noncomputable def coinRuntime (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope) :
    QueryImpl unifSpec (StateT (CoreState n source P KemSK (RandomState × Counts)) ProbComp) :=
  fun coin => stack (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope)
    (countedWord cfg rootIndex target world stop direction position) (.inl (.inl coin))

/-- The unchanged actual low coin has the same joint reply and projected reached state. -/
theorem coin_query_view (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (coin : unifSpec.Domain) (left right : CoreState n source P KemSK (RandomState × Counts))
    (same : coreProjection direction position left = coreProjection direction position right) :
    Prod.map id (coreProjection direction position) <$> (coinRuntime cfg rootIndex target world stop direction position scope coin).run left =
      Prod.map id (coreProjection direction position) <$> (coinRuntime cfg rootIndex target world stop direction position scope coin).run right := by
  unfold coinRuntime
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.low_coin cfg rootIndex target world stop direction position scope coin left,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.low_coin cfg rootIndex target world stop direction position scope coin right]
  simp only [Functor.map_map, Prod.map_def, id_eq, coin_next_projection direction position left right same]

/-- Arbitrary adaptive original coin programs retain their full sampled reply jointly with the complete projected reached state. -/
theorem coin_program_view {A : Type} (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp unifSpec A) (left right : CoreState n source P KemSK (RandomState × Counts))
    (same : coreProjection direction position left = coreProjection direction position right) :
    Prod.map id (coreProjection direction position) <$> (simulateQ (coinRuntime cfg rootIndex target world stop direction position scope) work).run left =
      Prod.map id (coreProjection direction position) <$> (simulateQ (coinRuntime cfg rootIndex target world stop direction position scope) work).run right :=
  projected_program_congr _ (coreProjection direction position) (coin_query_view cfg rootIndex target world stop direction position scope) work left right same

/-- The original byte sampler expressed over the same uniform-coin queries, with no changed distribution. -/
def byteWork : Nat → OracleComp unifSpec Pqxdh.Bytes
  | 0 => pure []
  | length + 1 => do
      let byte ← (unifSpec.query 255 : OracleComp unifSpec (Fin 256))
      let rest ← byteWork length
      pure (UInt8.ofNat byte.val :: rest)

/-- The original legacy/native/low coin compilation is exactly the same restricted original runtime query. -/
theorem legacy_coin_query (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (coin : unifSpec.Domain) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position scope (.inl coin) =
      coinRuntime cfg rootIndex target world stop direction position scope coin := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith, QueryImpl.apply_compose,
    RegistrationNativeLedger.legacyLift, RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
    RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query, coinRuntime]

/-- The complete original fresh-byte sampler runs the identical sequence of actual uniform callbacks. -/
theorem legacy_uniform_program (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (length : Nat) :
    simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position scope)
        (PqxdhDeploymentSecrecy.uniformBytes length) =
      simulateQ (coinRuntime cfg rootIndex target world stop direction position scope) (byteWork length) := by
  induction length with
  | zero => simp only [PqxdhDeploymentSecrecy.uniformBytes, byteWork, simulateQ_pure]
  | succ length ih =>
      simp only [PqxdhDeploymentSecrecy.uniformBytes, byteWork, PqxdhDeploymentSecrecy.coin,
        simulateQ_bind, simulateQ_spec_query, legacy_coin_query, ih, simulateQ_pure]

/-- Fresh bytes are sampled jointly with the full reached state under the unchanged runtime, for every original length. -/
theorem uniform_message_view (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (length : Nat) (left right : CoreState n source P KemSK (RandomState × Counts))
    (same : coreProjection direction position left = coreProjection direction position right) :
    Prod.map id (coreProjection direction position) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position scope)
          (PqxdhDeploymentSecrecy.uniformBytes length)).run left =
      Prod.map id (coreProjection direction position) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position scope)
          (PqxdhDeploymentSecrecy.uniformBytes length)).run right := by
  rw [legacy_uniform_program]
  exact coin_program_view cfg rootIndex target world stop direction position scope (byteWork length) left right same

omit primitive in
/-- The actual same-reply low update respects the kept client for every original public or refused constructor. -/
theorem after_low_same_view
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (observations : List (Option CellService.Handle))
    (view : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle)
    (left right : StateG CellService.Handle source KemSK) (same : clientView left = clientView right) :
    clientView (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope query reply observations view left) =
      clientView (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope query reply observations view right) := by
  obtain ⟨flag, tests, native, legacy, fresh, roots, snapshots, history⟩ := client_fields left right same
  change left.ledger.ledger.transcript.map (PqxdhDeploymentInterface.Entry.view .P) =
    right.ledger.ledger.transcript.map (PqxdhDeploymentInterface.Entry.view .P) at legacy
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG, clientView,
    flag, tests, native, legacy, fresh, roots, snapshots, history]

/-- The actual Word computation for every original send, including the original oversized refusal constructor. -/
noncomputable def sendLowWord (parsed : Nat) (destination : SendTarget) (plaintext : Pqxdh.Bytes) :
    StateT (State n source P KemSK × (Nat × (RandomState × Counts))) ProbComp
      (Option RawCtxSourceSend.Encrypted × List (Option CellService.Handle)) :=
  if bounded : plaintext.length ≤ Usize.max then
    match destination with
    | .server key => countedWord cfg rootIndex target world stop direction position
        (.low parsed (.inl (.inr (.serverSend key (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded)))))
    | .beacon owner => countedWord cfg rootIndex target world stop direction position
        (.low parsed (.inl (.inr (.beaconSend owner (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded)))))
  else match destination with
    | .server key => countedWord cfg rootIndex target world stop direction position (.low parsed (.inr (.serverSend key plaintext bounded)))
    | .beacon owner => countedWord cfg rootIndex target world stop direction position (.low parsed (.inr (.beaconSend owner plaintext bounded)))

/-- A refused send keeps its encrypted reply and actual ordered observations without a dependent cast. -/
def refusedDecoder (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Refused) :
    FixedVReply (source := source) (KemSK := KemSK) Nat (.low parsed (.inr query)) →
      (Option RawCtxSourceSend.Encrypted × List (Option CellService.Handle)) := by
  cases query <;> exact fun result => result.2

/-- Refused send replies and observations are already the literal fixed erasure carrier; their full reached state is retained. -/
theorem refused_word_view (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Refused)
    (left right : State n source P KemSK × (Nat × (RandomState × Counts)))
    (same : wordProjection direction position left = wordProjection direction position right) :
    Prod.map id (wordProjection direction position) <$>
        (countedWord cfg rootIndex target world stop direction position (.low parsed (.inr query))).run left =
      Prod.map id (wordProjection direction position) <$>
        (countedWord cfg rootIndex target world stop direction position (.low parsed (.inr query))).run right := by
  let decode : FixedVReply (source := source) (KemSK := KemSK) Nat (.low parsed (.inr query)) ×
      ViewType (wordProjection (n := n) (source := source) (P := P) (KemSK := KemSK) direction position) →
        ((Option RawCtxSourceSend.Encrypted × List (Option CellService.Handle)) ×
          ViewType (wordProjection (n := n) (source := source) (P := P) (KemSK := KemSK) direction position)) :=
    fun result => (refusedDecoder parsed query result.1, result.2)
  have project (before : State n source P KemSK)
      (result : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range (.low parsed (.inr query)) ×
        (State n source P KemSK × (Nat × (RandomState × Counts)))) :
      decode (wordResultView cfg world direction position (.low parsed (.inr query)) before result) =
        (result.1, wordProjection direction position result.2) := by
    cases query <;> rfl
  have law := word_fixed_congr cfg rootIndex target world stop direction position hcell (.low parsed (.inr query)) left right same
  have mapped := congrArg (fun work => decode <$> work) law
  simp only [Functor.map_map, project] at mapped
  convert mapped using 1
  rfl

/-- A send of the same sampled message has the same full encrypted reply, observations and reached projection on every original length branch. -/
theorem send_low_word_view (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (parsed : Nat) (destination : SendTarget) (plaintext : Pqxdh.Bytes)
    (left right : State n source P KemSK × (Nat × (RandomState × Counts)))
    (same : wordProjection direction position left = wordProjection direction position right) :
    Prod.map id (wordProjection direction position) <$>
        (sendLowWord cfg rootIndex target world stop direction position parsed destination plaintext).run left =
      Prod.map id (wordProjection direction position) <$>
        (sendLowWord cfg rootIndex target world stop direction position parsed destination plaintext).run right := by
  unfold sendLowWord
  split
  · cases destination with
    | server key =>
        exact public_word_map_congr cfg rootIndex target world stop direction position hcell parsed
          (.inr (.serverSend key _)) (fun reply observations projected => ((reply, observations), projected)) left right same
    | beacon owner =>
        exact public_word_map_congr cfg rootIndex target world stop direction position hcell parsed
          (.inr (.beaconSend owner _)) (fun reply observations projected => ((reply, observations), projected)) left right same
  · cases destination with
    | server key => exact refused_word_view cfg rootIndex target world stop direction position hcell parsed (.serverSend key plaintext _) left right same
    | beacon owner => exact refused_word_view cfg rootIndex target world stop direction position hcell parsed (.beaconSend owner plaintext _) left right same

/-- The actual client update associated with the same original public or refused send query. -/
noncomputable def sendAfterLow
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (destination : SendTarget) (plaintext : Pqxdh.Bytes) (reply : Option RawCtxSourceSend.Encrypted)
    (observations : List (Option CellService.Handle))
    (view : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle)
    (before : StateG CellService.Handle source KemSK) : StateG CellService.Handle source KemSK :=
  if bounded : plaintext.length ≤ Usize.max then
    match destination with
    | .server key => RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope
        (.inl (.inr (.serverSend key (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded)))) reply observations view before
    | .beacon owner => RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope
        (.inl (.inr (.beaconSend owner (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded)))) reply observations view before
  else match destination with
    | .server key => RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope (.inr (.serverSend key plaintext bounded)) reply observations view before
    | .beacon owner => RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope (.inr (.beaconSend owner plaintext bounded)) reply observations view before

omit primitive in
/-- The same actual send reply and observations determine the complete kept private update, including attempted-send snapshots. -/
theorem send_after_low_view
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (destination : SendTarget) (plaintext : Pqxdh.Bytes) (reply : Option RawCtxSourceSend.Encrypted)
    (observations : List (Option CellService.Handle))
    (view : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle)
    (left right : StateG CellService.Handle source KemSK) (same : clientView left = clientView right) :
    clientView (sendAfterLow scope destination plaintext reply observations view left) =
      clientView (sendAfterLow scope destination plaintext reply observations view right) := by
  unfold sendAfterLow
  split <;> cases destination <;> apply after_low_same_view <;> exact same

/-- The full original two-query send callback, with its same reached Word state and original private commit. -/
noncomputable def sendBelow
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (destination : SendTarget) (plaintext : Pqxdh.Bytes)
    (before : CoreState n source P KemSK (RandomState × Counts)) :
    ProbComp (Option RawCtxSourceSend.Encrypted × CoreState n source P KemSK (RandomState × Counts)) := do
  let view ← (countedWord cfg rootIndex target world stop direction position .view).run before.2
  let actual ← (sendLowWord cfg rootIndex target world stop direction position view.1.parsed destination plaintext).run view.2
  pure (actual.1.1, (sendAfterLow scope destination plaintext actual.1.1 actual.1.2 view.1 before.1, actual.2))

/-- The actual two-query same-message send retains its complete reply and projected reached state jointly, including oversized refusals. -/
theorem send_below_view (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (destination : SendTarget) (plaintext : Pqxdh.Bytes)
    (left right : CoreState n source P KemSK (RandomState × Counts))
    (same : coreProjection direction position left = coreProjection direction position right) :
    Prod.map id (coreProjection direction position) <$>
        sendBelow cfg rootIndex target world stop direction position scope destination plaintext left =ᵈ
      Prod.map id (coreProjection direction position) <$>
        sendBelow cfg rootIndex target world stop direction position scope destination plaintext right := by
  have clients := congrArg Prod.fst same
  have states := congrArg Prod.snd same
  change clientView left.1 = clientView right.1 at clients
  change wordProjection direction position left.2 = wordProjection direction position right.2 at states
  unfold sendBelow
  simp only [map_bind, bind_pure_comp]
  simp only [Functor.map_map]
  have first := verbatim_word_map_congr cfg rootIndex target world stop direction position hcell .view True.intro
    (fun reply projected => (reply, projected)) left.2 right.2 states
  apply fiber_bind_congr _ _ (Prod.map id (wordProjection direction position)) (Prod.map id (wordProjection direction position))
    _ _ (pure (none, coreProjection direction position left)) (first ▸ EvalDistEq.rfl)
  rintro ⟨leftView, leftLower⟩ _ ⟨rightView, rightLower⟩ _ equal
  have views := congrArg Prod.fst equal
  have lowers := congrArg Prod.snd equal
  change leftView = rightView at views
  change wordProjection direction position leftLower = wordProjection direction position rightLower at lowers
  cases views
  have suffix := send_low_word_view cfg rootIndex target world stop direction position hcell leftView.parsed destination plaintext leftLower rightLower lowers
  apply fiber_map_congr _ _ (Prod.map id (wordProjection direction position)) (Prod.map id (wordProjection direction position))
    _ _ (none, coreProjection direction position left) (suffix ▸ EvalDistEq.rfl)
  rintro ⟨⟨leftReply, leftObs⟩, leftAfter⟩ _ ⟨⟨rightReply, rightObs⟩, rightAfter⟩ _ equal
  have replies := congrArg Prod.fst equal
  have lower := congrArg Prod.snd equal
  change (leftReply, leftObs) = (rightReply, rightObs) at replies
  change wordProjection direction position leftAfter = wordProjection direction position rightAfter at lower
  cases replies
  have client := send_after_low_view scope destination plaintext leftReply leftObs leftView left.1 right.1 clients
  simp only [Prod.map_apply, id_eq, coreProjection, client, lower]

/-- The original public-or-refused low program for a finite send message, without a representability premise. -/
noncomputable def sendLowProgram (destination : SendTarget) (plaintext : Pqxdh.Bytes) :
    OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec (Option RawCtxSourceSend.Encrypted) :=
  if bounded : plaintext.length ≤ Usize.max then
    match destination with
    | .server key => RegistrationNativePlatformPublicAdapterLowSpec.publicQuery
        (.inr (.serverSend key (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded)))
    | .beacon owner => RegistrationNativePlatformPublicAdapterLowSpec.publicQuery
        (.inr (.beaconSend owner (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded)))
  else match destination with
    | .server key => RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inr (.serverSend key plaintext bounded))
    | .beacon owner => RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inr (.beaconSend owner plaintext bounded))

omit primitive in
/-- The original legacy send lowers to the identical original public-or-refused query. -/
theorem legacy_send_program (handle : PqxdhDeploymentInterface.Handle) (plaintext : Pqxdh.Bytes) :
    simulateQ (RegistrationNativePlatformPublicAdapterLedgerCompile.lower ∘ₛ RegistrationNativeLedger.legacyLift)
        (PqxdhDeploymentSecrecy.send handle plaintext) =
      sendLowProgram (match handle with | .peer key => .server key | .owner owner => .beacon owner) plaintext := by
  rw [QueryImpl.simulateQ_compose]
  cases handle with
  | peer key =>
      simp only [PqxdhDeploymentSecrecy.send, simulateQ_spec_query, RegistrationNativeLedger.legacyLift]
      have called := simulateQ_spec_query RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr (.serverSend key plaintext))
      convert called using 1 <;> rfl
  | owner index =>
      simp only [PqxdhDeploymentSecrecy.send, simulateQ_spec_query, RegistrationNativeLedger.legacyLift]
      have called := simulateQ_spec_query RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr (.beaconSend index plaintext))
      convert called using 1 <;> rfl

/-- Interpreting that original send performs exactly its view, low query and same reached-state private update. -/
theorem send_low_program_run
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (destination : SendTarget) (plaintext : Pqxdh.Bytes)
    (before : CoreState n source P KemSK (RandomState × Counts)) :
    (simulateQ (stack (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope)
      (countedWord cfg rootIndex target world stop direction position)) (sendLowProgram destination plaintext)).run before =
      sendBelow cfg rootIndex target world stop direction position scope destination plaintext before := by
  have queryRun (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
      (simulateQ (stack (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope)
        (countedWord cfg rootIndex target world stop direction position))
        (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query query :
          OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec
            (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query))).run before = (do
          let seen ← (countedWord cfg rootIndex target world stop direction position .view).run before.2
          let answer ← (countedWord cfg rootIndex target world stop direction position (.low seen.1.parsed query)).run seen.2
          pure (answer.1.1, (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG
            RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope query answer.1.1 answer.1.2 seen.1 before.1, answer.2))) := by
    rw [simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_run]
  unfold sendLowProgram
  split
  · rename_i bounded
    cases destination with
    | server key =>
        have actual := queryRun (.inl (.inr (.serverSend key (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded))))
        convert actual using 1
        simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, sendBelow, sendLowWord, sendAfterLow, bounded, ↓reduceDIte]
        rfl
    | beacon owner =>
        have actual := queryRun (.inl (.inr (.beaconSend owner (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext bounded))))
        convert actual using 1
        simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, sendBelow, sendLowWord, sendAfterLow, bounded, ↓reduceDIte]
        rfl
  · rename_i bounded
    cases destination with
    | server key =>
        have actual := queryRun (.inr (.serverSend key plaintext bounded))
        convert actual using 1
        simp only [sendBelow, sendLowWord, sendAfterLow, bounded, ↓reduceDIte]
        rfl
    | beacon owner =>
        have actual := queryRun (.inr (.beaconSend owner plaintext bounded))
        convert actual using 1
        simp only [sendBelow, sendLowWord, sendAfterLow, bounded, ↓reduceDIte]
        rfl

/-- The complete original legacy send is the same full callback on its actual reached state. -/
theorem legacy_send_run
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (handle : PqxdhDeploymentInterface.Handle) (plaintext : Pqxdh.Bytes)
    (before : CoreState n source P KemSK (RandomState × Counts)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position scope)
      (PqxdhDeploymentSecrecy.send handle plaintext)).run before =
      sendBelow cfg rootIndex target world stop direction position scope
        (match handle with | .peer key => .server key | .owner owner => .beacon owner) plaintext before := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith, QueryImpl.simulateQ_compose]
  rw [← QueryImpl.simulateQ_compose RegistrationNativePlatformPublicAdapterLedgerCompile.lower RegistrationNativeLedger.legacyLift, legacy_send_program]
  exact send_low_program_run cfg rootIndex target world stop direction position scope _ plaintext before

/-- The actual original legacy send keeps the same full reply and reached projection for the sampled message. -/
theorem legacy_send_view (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (handle : PqxdhDeploymentInterface.Handle) (plaintext : Pqxdh.Bytes)
    (left right : CoreState n source P KemSK (RandomState × Counts))
    (same : coreProjection direction position left = coreProjection direction position right) :
    Prod.map id (coreProjection direction position) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position scope)
          (PqxdhDeploymentSecrecy.send handle plaintext)).run left =ᵈ
      Prod.map id (coreProjection direction position) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position scope)
          (PqxdhDeploymentSecrecy.send handle plaintext)).run right := by
  simpa only [legacy_send_run] using
    send_below_view cfg rootIndex target world stop direction position hcell scope
      (match handle with | .peer key => .server key | .owner owner => .beacon owner) plaintext left right same

end Sampling
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_word_next_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_word_next_exact
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_word_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_word_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_client_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_client_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coreProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coreProjection
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_word_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_word_projection
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_next_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_next_projection
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_next_projection includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_word_projection,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_client_view]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coinRuntime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coinRuntime
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_query_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_query_view
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_query_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.low_coin,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_next_projection]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_program_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_program_view
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_program_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.projected_program_congr]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.byteWork' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.byteWork
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_coin_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_coin_query
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_uniform_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_uniform_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.uniform_message_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.uniform_message_view
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.uniform_message_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_uniform_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coin_program_view]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.after_low_same_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.after_low_same_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.sendLowWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.sendLowWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.refusedDecoder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.refusedDecoder
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.refused_word_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.refused_word_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_low_word_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_low_word_view
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_low_word_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_word_map_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.refused_word_view]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.sendAfterLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.sendAfterLow
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_after_low_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_after_low_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.sendBelow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.sendBelow
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_below_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_below_view
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_below_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fiber_bind_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fiber_map_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_low_word_view]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.sendLowProgram' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.sendLowProgram
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_send_program' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_send_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_low_program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_low_program_run
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_low_program_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_run]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_send_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_send_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_send_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_send_view
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_send_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_send_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.send_below_view]
