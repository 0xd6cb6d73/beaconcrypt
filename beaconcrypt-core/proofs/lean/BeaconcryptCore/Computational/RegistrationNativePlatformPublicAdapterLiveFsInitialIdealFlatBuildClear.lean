-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFront
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlotCall

/-! `BuildClear` holds for the actual counted Word at every state, so the slot property, `challenge_slot` and both halves of `decision_bad` hold unconditionally.

The proof follows one view and one Build of the counted Word. The view is a pure read: it masks the current uniform counter, returns the public view of the masked state and leaves the Known counter, the random CTX state and both seal counters unchanged. If the view shows the hidden-root handle as the token of a session, then the masked state stores a token for that session whose reference the root table maps to the hidden root. The Build that follows takes exactly this token, so its known-seal charge is the known-seal charge of the hidden root at the first Server-to-Beacon cell, which is zero. A raw low Build query reaches the typed Build command once, with the same session; the typed command only converts the reply.

A known-seal bound of zero on the compiled Build means that the counted random CTX source never meets a known-key seal on any supported path, so the known-seal counter is unchanged. The produced-frame journal of the reached Word state equals the journal before the Build. Together this is `BuildClear` at every state, with no invariant and no premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildClear
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec View)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply stack_run)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx randomCtx)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts countStamp count_result)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (wordWith serviceWith knownWith)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames (producedOf)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFront (buildKnownFunding compiled_build_known)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlotCall (wordI BuildClear challenge_slot_of_build
  decision_bad_of_build)
open RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute (ctxDecode initialCtxDecision)
open CtxRomAuth AdaptiveCtxReceive

/-- A compiled CTX program with no known-key seal keeps the known-seal counter of the counted random CTX source on every supported result. -/
theorem counted_known_keep {A : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (work : OracleComp AdaptiveCtxDynamicKnownKeys.Spec A) (bounded : work.IsQueryBoundP knownSealQuery 0)
    (before : RandomState × Counts) (result : A × (RandomState × Counts))
    (reached : result ∈ support ((simulateQ (countedCtx decode crypto) work).run before)) :
    result.2.2.2 = before.2.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
    subst result
    rfl
  | query_bind query rest ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
    obtain ⟨called, calledSupported, continued⟩ := reached
    have stamped := (count_result (randomCtx decode crypto) query before called calledSupported).2
    have quiet : ¬ knownSealQuery query := by
      rcases bounded.1 with quiet | impossible
      · exact quiet
      · exact absurd impossible (Nat.lt_irrefl 0)
    have restBound : (rest called.1).IsQueryBoundP knownSealQuery 0 := by
      simpa only [quiet, ite_false] using bounded.2 called.1
    rw [ih called.1 restBound called.2 result continued, stamped]
    rcases query with selected | known
    · rfl
    · have notSeal : ¬ AdaptiveCtxQueryBounds.SourceSeal known.request := quiet
      simp only [countStamp, notSeal, ite_false, Nat.add_zero]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildClear.counted_known_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildClear.counted_known_keep

private theorem low_map_apply {X Y S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = (fun actual => (f actual.1, actual.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

section Word
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : Session budget)

/-- The typed Build command keeps the Build method's known-seal charge and produced-frame journal through its reply conversion. -/
theorem compiled_typed_build_known (world : CellService.World) (stop : Direction → Nat) (direction : Direction)
    (ordinal : Nat) (exposed : Bool) (handle : Nat) (application : Option (Slice U8))
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.build handle application))).run before))).run
        counter).IsQueryBoundP knownSealQuery (buildKnownFunding direction ordinal handle before.2) ∧
    ∀ result, result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.build handle application))).run before))).run counter) →
      producedOf result.1.2.2 = producedOf before.2 := by
  have built := compiled_build_known cfg.setup.source world stop direction ordinal
    RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential cfg.reservePeer
    cfg.helper cfg.writer handle application before.2 counter
  change ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
    ((Component.Commands.liftObserved (_ <$> Build.build cfg.setup.source
      RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential cfg.reservePeer
      cfg.helper cfg.writer handle application)).run before))).run counter).IsQueryBoundP _ _ ∧
    ∀ result, result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.liftObserved (_ <$> Build.build cfg.setup.source
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential cfg.reservePeer
        cfg.helper cfg.writer handle application)).run before))).run counter) → producedOf result.1.2.2 = producedOf before.2
  simp only [Component.Commands.lift_observed_run, StateT.run_map, simulateQ_map, Functor.map_map, isQueryBoundP_map_iff,
    support_map]
  refine ⟨built.1, ?_⟩
  rintro result ⟨actual, queried, rfl⟩
  exact built.2 actual queried

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildClear.compiled_typed_build_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildClear.compiled_typed_build_known

private theorem low_build_run (parsed session : Nat) (payload : Option (Slice U8)) (before : State n source P KemSK) :
    ∃ reply : RegistrationNativeRawAdapter.TypedSpec.Range
        (.inr (.build session (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)))) ×
        (List (Option CellService.Handle) × State n source P KemSK) →
        (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range
          (.low parsed (.inl (.inr (.build session payload)))) × State n source P KemSK,
      (∀ result, (reply result).2 = result.2.2) ∧
      (Component.wordQueries cfg rootIndex target (.low parsed (.inl (.inr (.build session payload))))).run before =
        reply <$> (Component.Commands.typedQueries cfg rootIndex
          (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed (n := n) (source := source) (KemSK := KemSK)
            cfg.selectedAccept (.inl (.inl (parsed, .inl (.inr (.build session payload))))))
          (.inr (.build session (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))))).run
          ([], before) := by
  refine ⟨fun result => ((RegistrationNativeRawAdapter.responseOption result.1, result.2.1), result.2.2),
    fun _ => rfl, ?_⟩
  have adapted : simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter (.inl (.inr (.build session payload)))) =
      Functor.map (β := RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range (.inl (.inr (.build session payload))))
        RegistrationNativeRawAdapter.responseOption
        (RegistrationNativeRawAdapter.TypedSpec.query
          (.inr (.build session (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)))) :
            OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
    simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
      RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand]
    exact simulateQ_spec_query _ _
  dsimp only [Component.wordQueries, Component.Commands.lowQueries, StateT.run]
  rw [adapted]
  erw [simulateQ_map, simulateQ_spec_query, low_map_apply, Functor.map_map]
  rfl

/-- A raw low Build query of a session keeps the known-seal charge and the produced-frame journal of the Build of that session. -/
theorem compiled_low_build_known (world : CellService.World) (stop : Direction → Nat) (direction : Direction)
    (ordinal : Nat) (parsed session : Nat) (payload : Option (Slice U8)) (before : State n source P KemSK)
    (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.wordQueries cfg rootIndex target (.low parsed (.inl (.inr (.build session payload))))).run before))).run
        counter).IsQueryBoundP knownSealQuery (buildKnownFunding direction ordinal session before) ∧
    ∀ result, result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.wordQueries cfg rootIndex target (.low parsed (.inl (.inr (.build session payload))))).run before))).run
        counter) → producedOf result.1.2 = producedOf before := by
  have typed := compiled_typed_build_known cfg rootIndex world stop direction ordinal
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed (n := n) (source := source) (KemSK := KemSK)
      cfg.selectedAccept (.inl (.inl (parsed, .inl (.inr (.build session payload))))))
    session (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)) ([], before) counter
  obtain ⟨reply, keeps, run⟩ := low_build_run cfg rootIndex target parsed session payload before
  rw [run, simulateQ_map, simulateQ_map, StateT.run_map, isQueryBoundP_map_iff, support_map]
  refine ⟨typed.1, ?_⟩
  rintro result ⟨actual, queried, rfl⟩
  rw [show ((reply actual.1).2 : State n source P KemSK) = actual.1.2.2 from keeps actual.1]
  exact typed.2 actual queried

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildClear.compiled_low_build_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildClear.compiled_low_build_known

omit primitive in
/-- A view token naming the hidden root makes the Build of that session spend no known-key seal. -/
theorem root_funding (word : State n source P KemSK) (session : Nat)
    (rooted : (view (maskNative word.1.1)).tokens session = some .root) :
    buildKnownFunding .serverToBeacon 0 session (afterRead word) = 0 := by
  unfold buildKnownFunding
  cases found : word.1.1.server.sessions[session]? with
  | none =>
    simp [view, maskNative, found] at rooted
  | some stored =>
    cases stored with
    | none =>
      simp [view, maskNative, found] at rooted
    | some ready =>
      simp only [view, maskNative, found, Option.join, Option.bind_some, id, Option.map_some,
        Option.some.injEq] at rooted
      simp only [afterRead, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take, frontendPart,
        maskNative, found, rooted, knownBirthCharge,
        RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverBirthSealCharge]
      decide

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildClear.root_funding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildClear.root_funding

variable (world : CellService.World)

private theorem view_support
    (before : State n source P KemSK × (Nat × (RandomState × Counts)))
    (viewed : View CellService.Handle × (State n source P KemSK × (Nat × (RandomState × Counts))))
    (reached : viewed ∈ support ((wordI cfg rootIndex target world .view).run before)) :
    viewed = (view (maskNative before.1.1.1), (afterRead before.1, before.2)) := by
  rcases before with ⟨word, lower⟩
  simp only [wordI, wordWith] at reached
  rw [stack_apply, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  simp only [Component.wordQueries, Component.viewWord, Component.cellWork, viewQuery, StateT.run, simulateQ_pure] at called
  subst called
  rfl

/-- `BuildClear` holds for the actual counted Word at every state. -/
theorem build_clear : BuildClear cfg rootIndex target world := by
  intro before session payload viewed seen rooted built reached
  have viewedSame := view_support cfg rootIndex target world before viewed seen
  subst viewedSame
  rcases before with ⟨word, next, lower⟩
  have funding := root_funding word session rooted
  have low := compiled_low_build_known cfg rootIndex target world (stopFrom .serverToBeacon 0) .serverToBeacon 0
    (view (maskNative word.1.1)).parsed session (some payload) (afterRead word) next
  rw [funding] at low
  simp only [wordI, wordWith] at reached
  rw [stack_apply, support_map] at reached
  obtain ⟨stacked, stackedSupported, rfl⟩ := reached
  simp only [serviceWith, QueryImpl.simulateQ_compose, knownWith] at stackedSupported
  have nested := stack_run Known.compiler (countedCtx ctxDecode cfg.setup.source.crypto)
    (simulateQ (evaluateCells cfg.setup.source world (stopFrom .serverToBeacon 0) .serverToBeacon 0)
      ((Component.wordQueries cfg rootIndex target
        (.low (view (maskNative word.1.1)).parsed (.inl (.inr (.build session (some payload)))))).run (afterRead word)))
    next lower
  have counted : ((stacked.1, stacked.2.1), stacked.2.2) ∈ support ((simulateQ (countedCtx ctxDecode cfg.setup.source.crypto)
      ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world (stopFrom .serverToBeacon 0) .serverToBeacon 0)
        ((Component.wordQueries cfg rootIndex target
          (.low (view (maskNative word.1.1)).parsed (.inl (.inr (.build session (some payload)))))).run
            (afterRead word)))).run next)).run lower) := by
    rw [nested, support_map]
    exact ⟨stacked, stackedSupported, rfl⟩
  have keep := counted_known_keep ctxDecode cfg.setup.source.crypto _ low.1 lower _ counted
  have compiled : (stacked.1, stacked.2.1) ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells cfg.setup.source world (stopFrom .serverToBeacon 0) .serverToBeacon 0)
        ((Component.wordQueries cfg rootIndex target
          (.low (view (maskNative word.1.1)).parsed (.inl (.inr (.build session (some payload)))))).run
            (afterRead word)))).run next) := by
    apply support_simulateQ_run'_subset (countedCtx ctxDecode cfg.setup.source.crypto) _ lower
    rw [StateT.run'_eq, support_map]
    exact ⟨_, counted, rfl⟩
  have frame := low.2 _ compiled
  constructor
  · exact Nat.le_of_eq keep
  · exact Nat.le_of_eq (congrArg List.length frame)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildClear.build_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildClear.build_clear

end Word

section Assembly
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat (ZI zCfg initialIdealRun badOut)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Rng Error Value : Type}
variable {base : OracleSpec I}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := Rng) (Error := Error) (source := source) setup checks)
variable [AdapterServerConstructorPrimitive.Standard]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)
variable (identityIndex : Nat) (identifier : U64) (rng : Rng) (previous : P)
variable (target : Session budget) (bit : Bool) (index : Fin (budget.accept + budget.finish)) (winning : Bool)

/-- Every winning result of the flattened initial ideal run has a clear escape receipt. -/
theorem challenge_slot :
    ∀ r ∈ support (initialIdealRun (n := n) configuration adversary identityIndex identifier rng previous
        target bit index),
      initialCtxDecision setup.source guess target bit index winning r.1 = true → r.2 = false :=
  challenge_slot_of_build configuration adversary guess identityIndex identifier rng previous target bit index winning
    (fun z => build_clear (zCfg configuration target z) index.val target z.2.2)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildClear.challenge_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildClear.challenge_slot

/-- Every supported result of the flattened initial ideal run whose stop flag or escape receipt is set has a false initial decision. -/
theorem decision_bad :
    ∀ r ∈ support (initialIdealRun (n := n) configuration adversary identityIndex identifier rng previous
        target bit index),
      badOut r → initialCtxDecision setup.source guess target bit index winning r.1 = false :=
  decision_bad_of_build configuration adversary guess identityIndex identifier rng previous target bit index winning
    (fun z => build_clear (zCfg configuration target z) index.val target z.2.2)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildClear.decision_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildClear.decision_bad

end Assembly

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildClear
