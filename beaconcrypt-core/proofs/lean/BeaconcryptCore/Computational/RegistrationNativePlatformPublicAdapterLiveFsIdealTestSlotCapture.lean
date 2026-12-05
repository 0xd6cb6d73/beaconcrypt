-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot

/-! The first actual test send captures its pre-call root and counter on the same supported Word execution. The original coin and refusal branches remain, and the selected-site capture supplies the local selected-chain input internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG lowG afterLowG)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope isSend)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (CoreState wordWith)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx randomCtx)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable {budget : PqxdhDeploymentInterface.Budget}
variable [primitive : AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
variable (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (position : Nat)

/-- The actual counted low callback uses the exact masked entering view, then the original low operation and same reached-state client update. -/
theorem low_run (scope : Option Scope) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : CoreState n source P KemSK (RandomState × Counts)) :
    (stack (lowG last scope) (wordWith cfg rootIndex target world stop direction position
      (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)) query).run before =
      (fun answer => (answer.1.1, (afterLowG last scope query answer.1.1 answer.1.2
        (view (maskNative before.2.1.1.1)) before.1, answer.2))) <$>
        (wordWith cfg rootIndex target world stop direction position
          (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
          (.low (view (maskNative before.2.1.1.1)).parsed query)).run (afterRead before.2.1, before.2.2) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_run,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.word_view]
  change (do
    let seen ← (pure (view (maskNative before.2.1.1.1), (afterRead before.2.1, before.2.2)) :
      ProbComp (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle ×
        (State n source P KemSK × (Nat × (RandomState × Counts)))))
    let answer ← (wordWith cfg rootIndex target world stop direction position
      (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
      (.low seen.1.parsed query)).run seen.2
    pure (answer.1.1, (afterLowG last scope query answer.1.1 answer.1.2 seen.1 before.1, answer.2))) = _
  rw [pure_bind, bind_pure_comp]

/-- The complete counted Word low operation retains the same selected-send bill on every public or refused constructor. -/
theorem word_low_counts (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner)
    (sends : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.lowSendOwner query = some owner)
    (before : State n source P KemSK × (Nat × (RandomState × Counts)))
    (selected : ∀ entry, kernel owner before.1.1.1 = some entry → entry.send_chain = (direction, .lineage position))
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option CellService.Handle)) ×
      (State n source P KemSK × (Nat × (RandomState × Counts))))
    (reached : result ∈ support ((wordWith cfg rootIndex target world stop direction position
      (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
      (.low parsed query)).run before)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2.2 = (before.2.2.2.1 + hits, before.2.2.2.2) ∧
      result.2.1.1.1.server.world.world.produced.length ≤ before.1.1.1.server.world.world.produced.length + hits := by
  unfold wordWith at reached
  rw [stack_apply, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.low_counts cfg world stop direction position
    (randomCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
    rootIndex parsed query owner sends before.1 selected before.2 actual called


omit primitive in
/-- The actual new capture consists of the same entering client root and masked native counter view. -/
noncomputable def captured (scope : Scope) (before : CoreState n source P KemSK (RandomState × Counts)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.Snapshot CellService.Handle :=
  ⟨scope, (view (maskNative before.2.1.1.1)).depth scope,
    before.1.roots (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner scope.handle),
    (view (maskNative before.2.1.1.1)).roster⟩

omit primitive in
/-- Each constructor recognized as a low owner send is an original attempted-send capture event. -/
theorem low_owner_send (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner)
    (sends : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.lowSendOwner query = some owner) :
    isSend query = true := by
  cases query with
  | inl query =>
      cases query with
      | inl coin => cases sends
      | inr command => cases command <;> first | rfl | cases sends
  | inr refused => cases refused <;> rfl

/-- Every actual attempted test send appends its entering capture, even when the optional ciphertext is absent. -/
theorem low_capture (scope : Scope) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (sends : isSend query = true) (before : CoreState n source P KemSK (RandomState × Counts))
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × CoreState n source P KemSK (RandomState × Counts))
    (reached : result ∈ support ((stack (lowG last (some scope)) (wordWith cfg rootIndex target world stop direction position
      (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)) query).run before)) :
    result.2.1.snapshots = before.1.snapshots ++ [captured scope before] := by
  rw [low_run, support_map] at reached
  obtain ⟨answer, _, rfl⟩ := reached
  change (if isSend query then before.1.snapshots ++ [captured scope before] else before.1.snapshots) = _
  rw [sends]
  rfl

omit primitive in
/-- The full reached counters and journal allow at most one selected seal, no known seal and no unpaired new frame. -/
def Bill (before after : CoreState n source P KemSK (RandomState × Counts)) : Prop :=
  ∃ hits : Nat, hits ≤ 1 ∧ after.2.2.2.2 = (before.2.2.2.2.1 + hits, before.2.2.2.2.2) ∧
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.produced after ≤
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.produced before + hits

/-- A first actual selected-site capture derives the sending coordinate and its full counted bill internally from the same supported call. -/
theorem low_selected_counts (scope : Scope) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (sends : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.lowSendOwner query =
      some (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner scope.handle))
    (before : CoreState n source P KemSK (RandomState × Counts))
    (held : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent before.1 before.2.1.1.1)
    (empty : before.1.snapshots = [])
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × CoreState n source P KemSK (RandomState × Counts))
    (reached : result ∈ support ((stack (lowG last (some scope)) (wordWith cfg rootIndex target world stop direction position
      (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)) query).run before))
    (located : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.HeadAt direction position result.2.1.snapshots) :
    Bill before result.2 := by
  have captures := low_capture cfg rootIndex target world stop direction position scope query (low_owner_send query _ sends) before result reached
  have fields : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.SnapshotAt direction position (captured scope before) := by
    obtain ⟨snapshot, head, fields⟩ := located
    rw [captures, empty, List.nil_append, List.head?_cons] at head
    cases head
    exact fields
  have chosen := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.selected_chain direction position
    before.1 (maskNative before.2.1.1.1) scope held fields.2.2 fields.1 fields.2.1
  rw [low_run, support_map] at reached
  obtain ⟨answer, called, rfl⟩ := reached
  exact word_low_counts cfg rootIndex target world stop direction position _ query _ sends
    (afterRead before.2.1, before.2.2) chosen answer called


omit primitive in
/-- The actual selected-send bill rules out the original whole-query escape predicate without a seal-presence condition. -/
theorem bill_escape
    (query : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Domain)
    (before after : CoreState n source P KemSK (RandomState × Counts)) (bill : Bill before after) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query before after = false := by
  obtain ⟨hits, _, counts, frames⟩ := bill
  have known := congrArg (fun value : Counts => value.2) counts
  have selected := congrArg (fun value : Counts => value.1) counts
  by_cases same : after.2.2.2.2.1 = before.2.2.2.2.1
  · have zero : hits = 0 := by omega
    have noFrame : ¬ RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.produced before <
        RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.produced after := by omega
    simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape,
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeStep, known, Nat.lt_irrefl,
      decide_false, Bool.false_or, noFrame, Bool.false_and, Bool.and_false]
  · simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape,
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeStep, known, Nat.lt_irrefl,
      decide_false, Bool.false_or, same, Bool.and_false]


attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.wordWith

/-- The actual legacy/native/lower send makes one capture on every representability branch and supplies the selected bill on that same reached result. -/
theorem legacy_send (scope : Scope) (plaintext : Pqxdh.Bytes)
    (before : CoreState n source P KemSK (RandomState × Counts))
    (result : Option RawCtxSourceSend.Encrypted × CoreState n source P KemSK (RandomState × Counts))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position (some scope))
      (PqxdhDeploymentSecrecy.send scope.handle plaintext)).run before)) :
    result.2.1.snapshots = before.1.snapshots ++ [captured scope before] ∧
      (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent before.1 before.2.1.1.1 →
        before.1.snapshots = [] →
        RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.HeadAt direction position result.2.1.snapshots →
        Bill before result.2) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith,
    QueryImpl.simulateQ_compose] at reached
  rcases scope with ⟨handle, left, right, clock⟩
  cases handle with
  | peer keyId =>
      simp only [PqxdhDeploymentSecrecy.send, simulateQ_spec_query, RegistrationNativeLedger.legacyLift] at reached
      change result ∈ support ((simulateQ
        (stack (lowG last (some ⟨.peer keyId, left, right, clock⟩))
          (wordWith cfg rootIndex target world stop direction position
            (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)))
        (simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
          (RegistrationNativeInterface.Spec.query (.inr (.serverSend keyId plaintext)) :
            OracleComp RegistrationNativeInterface.Spec (Option RawCtxSourceSend.Encrypted)))).run before) at reached
      rw [_root_.simulateQ_spec_query] at reached
      dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower] at reached
      dsimp only [OracleSpec.Range, OracleSpec.add_def, Sum.elim_inl, Sum.elim_inr, OracleSpec.ofFn, RegistrationNativeInterface.Spec, RegistrationNativeInterface.CommandSpec,
        RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.CommandSpec,
        RegistrationNativePlatformPublicAdapterLowSpec.Spec,
        RegistrationNativePlatformPublicAdapterInterface.Spec, RegistrationNativePlatformPublicAdapterInterface.CommandSpec,
        RegistrationNativePlatformPublicAdapterInterface.nativeCommand] at reached
      by_cases fits : plaintext.length ≤ Usize.max
      · have called : result ∈ support ((stack (lowG last (some ⟨.peer keyId, left, right, clock⟩))
            (wordWith cfg rootIndex target world stop direction position
              (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto))
              (.inl (.inr (.serverSend keyId (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext fits))))).run before) := by
          have raw : result ∈ support ((simulateQ
              (stack (lowG last (some ⟨.peer keyId, left, right, clock⟩))
                (wordWith cfg rootIndex target world stop direction position
                  (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)))
              (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inl (.inr (.serverSend keyId (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext fits)))) :
                OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec (Option RawCtxSourceSend.Encrypted))).run before) := by
            dsimp only [OracleSpec.Range, OracleSpec.add_def, Sum.elim_inl, Sum.elim_inr, OracleSpec.ofFn, RegistrationNativeInterface.Spec, RegistrationNativeInterface.CommandSpec,
              RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.CommandSpec,
              RegistrationNativePlatformPublicAdapterLowSpec.Spec, RegistrationNativePlatformPublicAdapterLowSpec.RefusedSpec,
              RegistrationNativePlatformPublicAdapterInterface.Spec, RegistrationNativePlatformPublicAdapterInterface.CommandSpec,
              RegistrationNativePlatformPublicAdapterInterface.nativeCommand] at reached ⊢
            simp only [fits, ↓reduceDIte, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery] at reached
            convert reached using 1
            rfl
          rw [_root_.simulateQ_spec_query] at raw
          exact raw
        constructor
        · exact low_capture cfg rootIndex target world stop direction position ⟨.peer keyId, left, right, clock⟩ (.inl (.inr (.serverSend keyId (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext fits)))) rfl before result called
        · intro held empty located
          exact low_selected_counts cfg rootIndex target world stop direction position ⟨.peer keyId, left, right, clock⟩ (.inl (.inr (.serverSend keyId (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext fits)))) rfl before held empty result called located
      · have called : result ∈ support ((stack (lowG last (some ⟨.peer keyId, left, right, clock⟩))
            (wordWith cfg rootIndex target world stop direction position
              (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto))
              (.inr (.serverSend keyId plaintext fits))).run before) := by
          have raw : result ∈ support ((simulateQ
              (stack (lowG last (some ⟨.peer keyId, left, right, clock⟩))
                (wordWith cfg rootIndex target world stop direction position
                  (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)))
              (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inr (.serverSend keyId plaintext fits)) :
                OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec (Option RawCtxSourceSend.Encrypted))).run before) := by
            dsimp only [OracleSpec.Range, OracleSpec.add_def, Sum.elim_inl, Sum.elim_inr, OracleSpec.ofFn, RegistrationNativeInterface.Spec, RegistrationNativeInterface.CommandSpec,
              RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.CommandSpec,
              RegistrationNativePlatformPublicAdapterLowSpec.Spec, RegistrationNativePlatformPublicAdapterLowSpec.RefusedSpec,
              RegistrationNativePlatformPublicAdapterInterface.Spec, RegistrationNativePlatformPublicAdapterInterface.CommandSpec,
              RegistrationNativePlatformPublicAdapterInterface.nativeCommand] at reached ⊢
            simp only [fits, ↓reduceDIte] at reached
            convert reached using 1
            rfl
          rw [_root_.simulateQ_spec_query] at raw
          exact raw
        constructor
        · exact low_capture cfg rootIndex target world stop direction position ⟨.peer keyId, left, right, clock⟩ (.inr (.serverSend keyId plaintext fits)) rfl before result called
        · intro held empty located
          exact low_selected_counts cfg rootIndex target world stop direction position ⟨.peer keyId, left, right, clock⟩ (.inr (.serverSend keyId plaintext fits)) rfl before held empty result called located
  | owner index =>
      simp only [PqxdhDeploymentSecrecy.send, simulateQ_spec_query, RegistrationNativeLedger.legacyLift] at reached
      change result ∈ support ((simulateQ
        (stack (lowG last (some ⟨.owner index, left, right, clock⟩))
          (wordWith cfg rootIndex target world stop direction position
            (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)))
        (simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
          (RegistrationNativeInterface.Spec.query (.inr (.beaconSend index plaintext)) :
            OracleComp RegistrationNativeInterface.Spec (Option RawCtxSourceSend.Encrypted)))).run before) at reached
      rw [_root_.simulateQ_spec_query] at reached
      dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower] at reached
      dsimp only [OracleSpec.Range, OracleSpec.add_def, Sum.elim_inl, Sum.elim_inr, OracleSpec.ofFn, RegistrationNativeInterface.Spec, RegistrationNativeInterface.CommandSpec,
        RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.CommandSpec,
        RegistrationNativePlatformPublicAdapterLowSpec.Spec,
        RegistrationNativePlatformPublicAdapterInterface.Spec, RegistrationNativePlatformPublicAdapterInterface.CommandSpec,
        RegistrationNativePlatformPublicAdapterInterface.nativeCommand] at reached
      by_cases fits : plaintext.length ≤ Usize.max
      · have called : result ∈ support ((stack (lowG last (some ⟨.owner index, left, right, clock⟩))
            (wordWith cfg rootIndex target world stop direction position
              (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto))
              (.inl (.inr (.beaconSend index (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext fits))))).run before) := by
          have raw : result ∈ support ((simulateQ
              (stack (lowG last (some ⟨.owner index, left, right, clock⟩))
                (wordWith cfg rootIndex target world stop direction position
                  (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)))
              (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inl (.inr (.beaconSend index (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext fits)))) :
                OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec (Option RawCtxSourceSend.Encrypted))).run before) := by
            dsimp only [OracleSpec.Range, OracleSpec.add_def, Sum.elim_inl, Sum.elim_inr, OracleSpec.ofFn, RegistrationNativeInterface.Spec, RegistrationNativeInterface.CommandSpec,
              RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.CommandSpec,
              RegistrationNativePlatformPublicAdapterLowSpec.Spec, RegistrationNativePlatformPublicAdapterLowSpec.RefusedSpec,
              RegistrationNativePlatformPublicAdapterInterface.Spec, RegistrationNativePlatformPublicAdapterInterface.CommandSpec,
              RegistrationNativePlatformPublicAdapterInterface.nativeCommand] at reached ⊢
            simp only [fits, ↓reduceDIte, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery] at reached
            convert reached using 1
            rfl
          rw [_root_.simulateQ_spec_query] at raw
          exact raw
        constructor
        · exact low_capture cfg rootIndex target world stop direction position ⟨.owner index, left, right, clock⟩ (.inl (.inr (.beaconSend index (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext fits)))) rfl before result called
        · intro held empty located
          exact low_selected_counts cfg rootIndex target world stop direction position ⟨.owner index, left, right, clock⟩ (.inl (.inr (.beaconSend index (RegistrationNativePlatformPublicAdapterSendRepresentability.slice plaintext fits)))) rfl before held empty result called located
      · have called : result ∈ support ((stack (lowG last (some ⟨.owner index, left, right, clock⟩))
            (wordWith cfg rootIndex target world stop direction position
              (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto))
              (.inr (.beaconSend index plaintext fits))).run before) := by
          have raw : result ∈ support ((simulateQ
              (stack (lowG last (some ⟨.owner index, left, right, clock⟩))
                (wordWith cfg rootIndex target world stop direction position
                  (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)))
              (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inr (.beaconSend index plaintext fits)) :
                OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec (Option RawCtxSourceSend.Encrypted))).run before) := by
            dsimp only [OracleSpec.Range, OracleSpec.add_def, Sum.elim_inl, Sum.elim_inr, OracleSpec.ofFn, RegistrationNativeInterface.Spec, RegistrationNativeInterface.CommandSpec,
              RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.CommandSpec,
              RegistrationNativePlatformPublicAdapterLowSpec.Spec, RegistrationNativePlatformPublicAdapterLowSpec.RefusedSpec,
              RegistrationNativePlatformPublicAdapterInterface.Spec, RegistrationNativePlatformPublicAdapterInterface.CommandSpec,
              RegistrationNativePlatformPublicAdapterInterface.nativeCommand] at reached ⊢
            simp only [fits, ↓reduceDIte] at reached
            convert reached using 1
            rfl
          rw [_root_.simulateQ_spec_query] at raw
          exact raw
        constructor
        · exact low_capture cfg rootIndex target world stop direction position ⟨.owner index, left, right, clock⟩ (.inr (.beaconSend index plaintext fits)) rfl before result called
        · intro held empty located
          exact low_selected_counts cfg rootIndex target world stop direction position ⟨.owner index, left, right, clock⟩ (.inr (.beaconSend index plaintext fits)) rfl before held empty result called located


omit primitive in
/-- The real first-test coin keeps every client root and native kernel lookup, so coherence holds at the subsequent send. -/
theorem coin_coherent (before : CoreState n source P KemSK (RandomState × Counts))
    (held : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent before.1 before.2.1.1.1) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coinNext before).1
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coinNext before).2.1.1.1 := by
  intro owner info found atRoot
  obtain ⟨entry, present, aligned⟩ := held owner info found atRoot
  refine ⟨entry, ?_, aligned⟩
  cases owner <;> exact present

omit primitive in
/-- The accepted coinNext keeps both actual seal counters and the produced journal, preserving the whole-query bill. -/
theorem bill_coin (before after : CoreState n source P KemSK (RandomState × Counts)) :
    Bill (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coinNext before) after = Bill before after := rfl


/-- The actual first admitted fixed-bit test retains its real coin, creates one first capture and bills the same whole query if that capture is selected. -/
theorem first_test (bit : Bool) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (before : CoreState n source P KemSK (RandomState × Counts))
    (held : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent before.1 before.2.1.1.1)
    (empty : before.1.snapshots = []) (waiting : before.1.ledger.ledger.test = none)
    (allowed : PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (result : Option RawCtxSourceSend.Encrypted × CoreState n source P KemSK (RandomState × Counts))
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.innerFlat
      cfg rootIndex target world stop direction position
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst bit) serverKid bounds
      (.inl (.inr (.test handle left right)))).run before)) :
    ∃ snapshot, result.2.1.snapshots = [snapshot] ∧
      (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.SnapshotAt direction position snapshot → Bill before result.2) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.inner_test_run] at reached
  dsimp only [OracleSpec.Range, OracleSpec.add_def, Sum.elim_inl, Sum.elim_inr, OracleSpec.ofFn,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec,
    RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec,
    RegistrationNativePlatformPublicAdapterInterface.ModeSpec,
    RegistrationNativePlatformPublicAdapterInterface.nativeQuery,
    RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy,
    RegistrationNativeInterface.ModeSpec, RegistrationNativeInterface.FullSuccessSpec,
    PqxdhDeploymentInterface.SecrecySpec] at reached
  rw [support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith, StateT.run,
    allowed, ite_true, waiting] at called
  let scope : Scope := ⟨handle, left, right, before.1.ledger.transcript.length + before.1.history.observations.length⟩
  let recorded (chosen : Bool) (reply : Option RawCtxSourceSend.Encrypted) : PqxdhDeploymentSecrecy.Ledger :=
    {before.1.ledger.ledger.record (.inr (.test handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))) reply
      with test := some ⟨chosen, handle, 1⟩}
  change actual ∈ support ((simulateQ
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position (some scope))
    (do
      let chosen ← RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst bit
      let reply ← PqxdhDeploymentSecrecy.send handle
        (if chosen then TranscriptAuthParts.absSlice right else TranscriptAuthParts.absSlice left)
      pure (reply, recorded chosen reply) :
        OracleComp PqxdhDeploymentInterface.Spec (Option RawCtxSourceSend.Encrypted × PqxdhDeploymentSecrecy.Ledger))).run before) at called
  rw [simulateQ_bind, StateT.run_bind] at called
  obtain ⟨drawn, drawnAt, continued⟩ := OracleComp.mem_support_bind_peel _ _ called
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst, simulateQ_map,
    StateT.run_map] at drawnAt
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacy_coin] at drawnAt
  simp only [Functor.map_map, support_map] at drawnAt
  obtain ⟨value, _, rfl⟩ := drawnAt
  dsimp only at continued
  rw [simulateQ_bind, StateT.run_bind] at continued
  simp only [simulateQ_pure, StateT.run_pure] at continued
  obtain ⟨sent, sentAt, returned⟩ := OracleComp.mem_support_bind_peel _ _ continued
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst actual
  change ∃ snapshot, sent.2.1.snapshots = [snapshot] ∧
    (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.SnapshotAt direction position snapshot → Bill before sent.2)
  have sending := legacy_send cfg rootIndex target world stop direction position scope
    (if bit then TranscriptAuthParts.absSlice right else TranscriptAuthParts.absSlice left)
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coinNext before) sent sentAt
  have emptyCoin : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coinNext before).1.snapshots = [] := empty
  refine ⟨captured scope (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coinNext before), ?_, ?_⟩
  · simpa only [emptyCoin, List.nil_append] using sending.1
  · intro fields
    have head : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.HeadAt direction position sent.2.1.snapshots := by
      refine ⟨_, ?_, fields⟩
      rw [sending.1, emptyCoin, List.nil_append, List.head?_cons]
    have bill := sending.2 (coin_coherent before held) emptyCoin head
    rw [bill_coin] at bill
    exact bill

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.low_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.low_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.low_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.word_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.word_low_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.word_low_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.word_low_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.low_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.captured' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.captured

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.captured includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.low_owner_send' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.low_owner_send

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.low_capture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.low_capture

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.low_capture includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.low_run]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.Bill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.Bill


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.low_selected_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.low_selected_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.low_selected_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.selected_chain,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.word_low_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.bill_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.bill_escape

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.bill_escape includes [
  Nat.lt_irrefl]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.legacy_send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.legacy_send

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.legacy_send includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.low_capture,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.low_selected_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.coin_coherent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.coin_coherent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.bill_coin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.bill_coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.first_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.first_test

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.first_test includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.legacy_send,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacy_coin]
