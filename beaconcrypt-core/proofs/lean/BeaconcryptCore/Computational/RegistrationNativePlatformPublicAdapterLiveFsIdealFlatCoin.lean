-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore

/-! Concrete below-ledger coins retain the actual pre-view and post-callback masks, effect bill, history tick and complete lower state. No coin answer is stored in these updates. The fixed-bit ledger still performs this real query; only its returned bit is replaced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx counted_coin)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (CoreState knownWith serviceWith wordWith)
open CtxRomAuth
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}

/-- The actual deterministic current-record update of one billed World coin followed by its native boundary. -/
def coinWordNext (before : State n source P KemSK) : State n source P KemSK :=
  let changed := addUniform (chargeKind .coin before.1.1.server.world.world) 1
  let current : Native n source P := { before.1.1 with
    server := { before.1.1.server with world := { before.1.1.server.world with world := changed } } }
  afterRead ((current, before.1.2), before.2)

/-- The view masks only the current native state before the low call, without making any source query. -/
theorem view_word (before : State n source P KemSK) :
    viewWord.run before = pure (view (maskNative before.1.1), afterRead before) := by
  rfl

/-- The actual World coin has one literal uniform query and an answer-independent full reached Word. -/
theorem beacon_coin (coin : unifSpec.Domain) (before : State n source P KemSK) :
    (BeaconFinish.beaconCoins coin).run before =
      (fun value => (value, coinWordNext before)) <$>
        (ServiceSpec.query (.inr (.inl (.inl (.inl coin)))) : OracleComp ServiceSpec _) := by
  simp only [BeaconFinish.beaconCoins, World.maskedQueries, finishNative, World.queries,
    worldWork, nativeWork, effects, sampled, StateT.run,
    PqxdhRecordLiftInterface.effectKind, PqxdhRecordLiftWorld.countCoin,
    simulateQ_map, simulateQ_spec_query, ctxQueries, Known.coin, Functor.map_map,
    bind_pure_comp]; rfl

variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- Both original raw/native adapters forward the same coin into the original typed branch with empty observations. -/
theorem low_word_coin (parsed : Nat) (coin : unifSpec.Domain) (before : State n source P KemSK) :
    (Commands.lowQueries cfg rootIndex parsed (.inl (.inl coin))).run before =
      (fun value => ((value, []), coinWordNext before)) <$>
        (ServiceSpec.query (.inr (.inl (.inl (.inl coin)))) : OracleComp ServiceSpec _) := by
  change (fun result => ((result.1, result.2.1), result.2.2)) <$>
    (Commands.liftObserved (BeaconFinish.beaconCoins coin)).run ([], before) = _
  rw [Commands.lift_observed_run, beacon_coin]
  simp only [Functor.map_map]

/-- Known-history allocation is unchanged by the actual selected ambient coin. -/
theorem known_coin (coin : unifSpec.Domain) (before : Nat × (RandomState × Counts)) :
    (knownWith (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
      (.inl (.inl (.inl coin)))).run before =
      (fun value => (value, before)) <$> (unifSpec.query coin : ProbComp _) := by
  unfold knownWith
  rw [stack_apply]
  have compiled : (Known.compiler (.inl (.inl (.inl coin)))).run before.1 =
      (fun answer => (answer, before.1)) <$>
        (AdaptiveCtxDynamicKnownKeys.Spec.query (.inl (.inl (.inl coin))) :
          OracleComp AdaptiveCtxDynamicKnownKeys.Spec _) := rfl
  rw [compiled, simulateQ_map, simulateQ_spec_query, StateT.run_map, counted_coin]
  simp only [Functor.map_map]

/-- The selected ambient coin crosses the actual fixed cell world with its complete lower state unchanged. -/
theorem service_coin (coin : unifSpec.Domain) (before : Nat × (RandomState × Counts)) :
    (serviceWith cfg world stop direction ordinal
      (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
      (.inr (.inl (.inl (.inl coin))))).run before =
      (fun value => (value, before)) <$> (unifSpec.query coin : ProbComp _) := by
  change (simulateQ (knownWith (countedCtx
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto))
    (Known.Spec.query (.inl (.inl (.inl coin))))).run before = _
  rw [simulateQ_spec_query, known_coin]

/-- The complete original view returns its masked pre-call observation and keeps the lower CTX carrier. -/
theorem word_view (before : State n source P KemSK × (Nat × (RandomState × Counts))) :
    (wordWith cfg rootIndex target world stop direction ordinal
      (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
      .view).run before =
      pure (view (maskNative before.1.1.1), (afterRead before.1, before.2)) := by
  unfold wordWith
  rw [stack_apply]
  change (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (serviceWith cfg world stop direction ordinal
      (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto))
      (viewWord.run before.1)).run before.2 = _
  rw [view_word]
  simp only [simulateQ_pure, StateT.run_pure, map_pure]

/-- The actual public low coin, including its empty observation list, has the same full answer-independent next state. -/
theorem word_coin (parsed : Nat) (coin : unifSpec.Domain)
    (before : State n source P KemSK × (Nat × (RandomState × Counts))) :
    (wordWith cfg rootIndex target world stop direction ordinal
      (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
      (.low parsed (.inl (.inl coin)))).run before =
      (fun value => ((value, []), (coinWordNext before.1, before.2))) <$>
        (unifSpec.query coin : ProbComp _) := by
  unfold wordWith
  rw [stack_apply]
  change (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (serviceWith cfg world stop direction ordinal
      (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto))
      ((Commands.lowQueries cfg rootIndex parsed (.inl (.inl coin))).run before.1)).run before.2 = _
  rw [low_word_coin, simulateQ_map, simulateQ_spec_query, StateT.run_map, service_coin]
  simp only [Functor.map_map]

/-- A low coin increments the original history position and keeps the ledger, roots, snapshots and sticky flag. -/
def coinClientNext (before : StateG CellService.Handle source KemSK) : StateG CellService.Handle source KemSK :=
  { before with history := RegistrationNativePlatformPublicAdapterLiveDisclosure.tick before.history }

omit primitive in
/-- The private client update is independent of every coin answer and of the current disclosure scope. -/
theorem after_low_coin {ObsT : Type} (lastOf : ObsT → Option CellService.Handle)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (coin : unifSpec.Domain) (value : Fin (coin + 1)) (observations : ObsT)
    (seen : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle)
    (before : StateG CellService.Handle source KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG lastOf scope
      (.inl (.inl coin)) value observations seen before = coinClientNext before := by
  cases scope <;> rfl

/-- The complete below-ledger next state includes both masks and the original history tick, retaining every lower coordinate. -/
def coinNext (before : CoreState n source P KemSK (RandomState × Counts)) :
    CoreState n source P KemSK (RandomState × Counts) :=
  (coinClientNext before.1, (coinWordNext (afterRead before.2.1), before.2.2))

section LowCoin
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.wordWith

/-- The literal low client performs its view and public coin before updating the complete client and Word states. -/
theorem low_coin
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (coin : unifSpec.Domain) (before : CoreState n source P KemSK (RandomState × Counts)) :
    (stack (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope)
      (wordWith cfg rootIndex target world stop direction ordinal
        (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto))
      (.inl (.inl coin))).run before =
      (fun value => (value, coinNext before)) <$> (unifSpec.query coin : ProbComp _) := by
  rw [stack_apply]
  have low : (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope
      (.inl (.inl coin))).run before.1 = (do
        let seen ← (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).query .view
        let answer ← (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).query
          (.low seen.parsed (.inl (.inl coin)))
        pure (answer.1, RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG
          RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope
          (.inl (.inl coin)) answer.1 answer.2 seen before.1)) := rfl
  rw [low]
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  rw [word_view]
  change (fun result => (result.1.1, (result.1.2, result.2))) <$> (do
    let answer ← (wordWith cfg rootIndex target world stop direction ordinal
      (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
      (.low (view (maskNative before.2.1.1.1)).parsed (.inl (.inl coin)))).run
        (afterRead before.2.1, before.2.2)
    pure ((answer.1.1, RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope (.inl (.inl coin))
      answer.1.1 answer.1.2 (view (maskNative before.2.1.1.1)) before.1), answer.2)) = _
  rw [word_coin]
  simp only [after_low_coin]
  rfl

/-- The original lowered ledger coin retains its actual uniform draw and has one full next state independent of its answer. -/
theorem coin_neutral
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (before : CoreState n source P KemSK (RandomState × Counts)) :
    (simulateQ (stack (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope)
      (wordWith cfg rootIndex target world stop direction ordinal
        (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)))
      (simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
        (simulateQ RegistrationNativeLedger.legacyLift (PqxdhDeploymentSecrecy.coin 1)))).run before =
      (fun value => (value, coinNext before)) <$> ($ᵗ (Fin 2) : ProbComp (Fin 2)) := by
  have lowered : simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
      (simulateQ RegistrationNativeLedger.legacyLift (PqxdhDeploymentSecrecy.coin 1)) =
      (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inl (.inl 1)) :
        OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec (Fin 2)) := rfl
  have uniform : (unifSpec.query 1 : ProbComp (Fin 2)) = ($ᵗ (Fin 2) : ProbComp (Fin 2)) := rfl
  rw [lowered, simulateQ_spec_query, ← uniform]
  exact low_coin cfg rootIndex target world stop direction ordinal scope 1 before

end LowCoin

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coinWordNext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coinWordNext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.view_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.view_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.beacon_coin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.beacon_coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.low_word_coin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.low_word_coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.known_coin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.known_coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.service_coin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.service_coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.word_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.word_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.word_coin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.word_coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coinClientNext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coinClientNext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.after_low_coin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.after_low_coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coinNext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coinNext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.low_coin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.low_coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coin_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coin_neutral

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coinWordNext excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.view_word includes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.beacon_coin includes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.low_word_coin includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.beacon_coin]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.known_coin includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.counted_coin]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.service_coin includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.known_coin]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.word_view includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.view_word]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.word_coin includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.low_word_coin, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.service_coin]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coinClientNext excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.after_low_coin excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coinNext excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.low_coin includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.word_view, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.word_coin, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.after_low_coin]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coin_neutral includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.low_coin]
