-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealStepsSecrecy
/-! Test counters follow the original admission and same-session gates on every supported callback. A later attempted test is therefore masked on reachable safe states, while the first test keeps its actual coin and original send. -/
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

/-- Every supported actual secrecy callback has exactly the original deterministic legacy test-count update. -/
theorem inner_secrecy_count_exact (draw : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (query : RegistrationNativePlatformPublicAdapterInterface.Secrecy)
    (before : CoreState n source P KemSK (RandomState × Counts))
    (result : Option RawCtxSourceSend.Encrypted × CoreState n source P KemSK (RandomState × Counts))
    (reached : result ∈ support ((innerFlat cfg rootIndex target world stop direction position draw serverKid bounds (.inl (.inr query))).run before)) :
    testCount result.2.1.ledger.ledger = nextTestCount cfg.setup.source.crypto codecP serverKid
      (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy query)) before.1.ledger.ledger := by
  rw [inner_secrecy_run] at reached
  obtain ⟨actual, present, equal⟩ := OracleComp.mem_support_map_peel _ _ reached
  subst result
  have original := supported_state_interpretation _ _ before actual present
  have counted := legacy_count_exact draw cfg.setup.source.crypto codecP serverKid bounds
    (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy query)) before.1.ledger.ledger actual.1 original
  exact counted

/-- The outer original escape observer retains exactly that same actual callback and test-count update. -/
theorem record_secrecy_count_exact (bit : Bool) (query : RegistrationNativePlatformPublicAdapterInterface.Secrecy)
    (before : FlatState n source P KemSK)
    (result : Option RawCtxSourceSend.Encrypted × FlatState n source P KemSK)
    (reached : result ∈ support ((recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr query))).run before)) :
    testCount result.2.1.1.ledger.ledger = nextTestCount cfg.setup.source.crypto codecP serverKid
      (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy query)) before.1.1.ledger.ledger := by
  have actual := RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_result
    (innerFlat cfg rootIndex target world stop direction position (drawConst bit) serverKid bounds)
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape (.inl (.inr query)) before result reached
  exact inner_secrecy_count_exact cfg rootIndex target world stop direction position serverKid bounds (drawConst bit) query before.1 (result.1, result.2.1) actual.1

/-- Every supported same-session later test reaches count at least two, retaining all original optional send outcomes. -/
theorem later_test_bad (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (before : FlatState n source P KemSK) (session : PqxdhDeploymentSecrecy.TestState)
    (present : before.1.1.ledger.ledger.test = some session) (positive : 1 ≤ session.count)
    (admitted : PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (sameSession : PqxdhDeploymentSecrecy.SameSession cfg.setup.source.crypto codecP serverKid before.1.1.ledger.ledger.transcript session.first handle)
    (result : Option RawCtxSourceSend.Encrypted × FlatState n source P KemSK)
    (reached : result ∈ support ((recordFamily cfg rootIndex target world stop direction position serverKid bounds bit
      (.inl (.inr (.test handle left right)))).run before)) : badR (piR direction position result.2) := by
  have count := record_secrecy_count_exact cfg rootIndex target world stop direction position serverKid bounds bit (.test handle left right) before result reached
  simp only [RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy, nextTestCount, admitted, present, sameSession, ↓reduceIte] at count
  have large : 2 ≤ testCount result.2.1.1.ledger.ledger := by omega
  exact (bad_factors direction position result.2).2 (Or.inr (Or.inr large))

omit primitive in
/-- A constant observation on every actual supported result has exactly the pure constant law. -/
theorem supported_constant_law {A B : Type} (work : ProbComp A) (f : A → B) (value : B)
    (constant : ∀ result ∈ support work, f result = value) : f <$> work =ᵈ (pure value : ProbComp B) := by
  have mapped := map_support_congr work f (fun _ => value) constant
  exact mapped ▸ OracleComp.EvalDistEq.map_const work value

/-- A later admitted same-session test has the constant masked law, independently of its stored bit and optional send reply. -/
theorem later_test_masked_none (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (before : FlatState n source P KemSK) (session : PqxdhDeploymentSecrecy.TestState)
    (present : before.1.1.ledger.ledger.test = some session) (positive : 1 ≤ session.count)
    (admitted : PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (sameSession : PqxdhDeploymentSecrecy.SameSession cfg.setup.source.crypto codecP serverKid before.1.1.ledger.ledger.transcript session.first handle) :
    maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.test handle left right)))).run before =ᵈ
      (pure none : ProbComp (Option (Option RawCtxSourceSend.Encrypted × TauR n source P KemSK))) := by
  rw [Functor.map_map]
  apply supported_constant_law
  intro result reached
  have bad := later_test_bad cfg rootIndex target world stop direction position serverKid bounds bit handle left right before session present positive admitted sameSession result reached
  simp only [Prod.map_def, maskOut, bad, ↓reduceIte]
  rfl

/-- The actual test wrapper retains the original first-test escape cut at the entering state and the complete returned callback. -/
theorem record_test_ledger_run (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (before : FlatState n source P KemSK) :
    (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.test handle left right)))).run before =
      (fun result => (result.1, (result.2, before.2 ||
        RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape (.inl (.inr (.test handle left right))) before.1 result.2))) <$>
        secrecyPost before.1 (.test handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)) <$>
          (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith cfg rootIndex target world stop direction position
            (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG (.inr (.test handle left right)) before.1.1))
            ((ledgerImplWith (drawConst bit) cfg.setup.source.crypto codecP serverKid bounds
              (.inr (.test handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)))).run before.1.1.ledger.ledger)).run before.1 := by
  change (fun actual => (actual.1, (actual.2, before.2 ||
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape (.inl (.inr (.test handle left right))) before.1 actual.2))) <$>
      (innerFlat cfg rootIndex target world stop direction position (drawConst bit) serverKid bounds (.inl (.inr (.test handle left right)))).run before.1 = _
  rw [inner_secrecy_run]
  rfl

/-- An original inadmissible test records its refusal and leaves the complete lower state and outer escape unchanged. -/
theorem record_test_not_admitted_run (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (refused : ¬PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (before : FlatState n source P KemSK) :
    (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.test handle left right)))).run before =
      pure (none, ((secrecyPost before.1 (.test handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
        ((none, before.1.1.ledger.ledger.record (.inr (.test handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))) none), before.1)).2, before.2)) := by
  rw [record_test_ledger_run]
  simp only [ledgerImplWith, refused, ↓reduceIte, StateT.run, simulateQ_pure, interpreted_pure_apply, map_pure]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeStep,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger, refused, decide_false,
    Bool.and_false, Bool.false_and, Bool.or_false]
  rfl

/-- An admitted test on another session also records its original refusal without a draw or send or outer escape change. -/
theorem record_test_other_session_run (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (admitted : PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (before : FlatState n source P KemSK) (session : PqxdhDeploymentSecrecy.TestState)
    (present : before.1.1.ledger.ledger.test = some session)
    (other : ¬PqxdhDeploymentSecrecy.SameSession cfg.setup.source.crypto codecP serverKid before.1.1.ledger.ledger.transcript session.first handle) :
    (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.test handle left right)))).run before =
      pure (none, ((secrecyPost before.1 (.test handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
        ((none, before.1.1.ledger.ledger.record (.inr (.test handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))) none), before.1)).2, before.2)) := by
  rw [record_test_ledger_run]
  simp only [ledgerImplWith, admitted, present, other, ↓reduceIte, StateT.run, simulateQ_pure, interpreted_pure_apply, map_pure]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeStep,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.first, present, Option.isNone_some, Bool.false_and, Bool.or_false]
  rfl

omit primitive in
/-- The kept legacy view identifies the stored first handle and count and the original same-session gate, without revealing either bit. -/
theorem test_sessions_view (crypto : Pqxdh.Crypto) {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (kid : U64) (handle : PqxdhDeploymentInterface.Handle)
    (left right : StateG CellService.Handle source KemSK) (same : clientView left = clientView right)
    (leftSession rightSession : PqxdhDeploymentSecrecy.TestState)
    (leftPresent : left.ledger.ledger.test = some leftSession) (rightPresent : right.ledger.ledger.test = some rightSession) :
    leftSession.first = rightSession.first ∧ leftSession.count = rightSession.count ∧
      (PqxdhDeploymentSecrecy.SameSession crypto codec kid left.ledger.ledger.transcript leftSession.first handle ↔
        PqxdhDeploymentSecrecy.SameSession crypto codec kid right.ledger.ledger.transcript rightSession.first handle) := by
  have tests := (client_fields left right same).2.1
  have transcript := (client_fields left right same).2.2.2.1
  simp only [leftPresent, rightPresent, Option.map_some, Option.some.injEq, Prod.mk.injEq] at tests
  refine ⟨tests.1, tests.2, ?_⟩
  rw [tests.1]
  exact PqxdhRecordLiftHiding.sameSession_view crypto codec kid left.ledger.ledger.transcript right.ledger.ledger.transcript transcript rightSession.first handle

omit primitive in
/-- An original pure test refusal records the same public entries and complete reached state from view-equal inputs. -/
theorem test_refusal_value_view (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (leftBefore rightBefore : FlatState n source P KemSK) (same : piR direction position leftBefore = piR direction position rightBefore) :
    ((none : Option RawCtxSourceSend.Encrypted), piR direction position ((secrecyPost leftBefore.1 (.test handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
      ((none, leftBefore.1.1.ledger.ledger.record (.inr (.test handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))) none), leftBefore.1)).2, leftBefore.2)) =
      ((none : Option RawCtxSourceSend.Encrypted), piR direction position ((secrecyPost rightBefore.1 (.test handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
        ((none, rightBefore.1.1.ledger.ledger.record (.inr (.test handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))) none), rightBefore.1)).2, rightBefore.2)) := by
  obtain ⟨clients, lowers, _⟩ := piR_fields direction position leftBefore rightBefore same
  have entering : coreProjection direction position leftBefore.1 = coreProjection direction position rightBefore.1 := Prod.ext clients lowers
  have ledger := legacy_record_view (.test handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)) none
    leftBefore.1.1.ledger.ledger rightBefore.1.1.ledger.ledger (client_legacy_bit_view leftBefore.1.1 rightBefore.1.1 clients)
  exact secrecy_post_piR direction position _ none leftBefore rightBefore same _ _ ledger leftBefore.1 rightBefore.1 entering

/-- Original inadmissible tests retain their full projected law from arbitrary view-equal inputs. -/
theorem test_not_admitted_congr (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (refused : ¬PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (leftBefore rightBefore : FlatState n source P KemSK) (same : piR direction position leftBefore = piR direction position rightBefore) :
    Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.test handle left right)))).run leftBefore =ᵈ
      Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.test handle left right)))).run rightBefore := by
  rw [record_test_not_admitted_run cfg rootIndex target world stop direction position serverKid bounds bit handle left right refused leftBefore,
    record_test_not_admitted_run cfg rootIndex target world stop direction position serverKid bounds bit handle left right refused rightBefore]
  apply RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.eq_dist
  exact congrArg (fun result => (pure result : ProbComp _)) (test_refusal_value_view direction position handle left right leftBefore rightBefore same)

/-- Original other-session refusals also retain the full projected law even when the erased stored bits differ. -/
theorem test_other_session_congr (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (admitted : PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (leftBefore rightBefore : FlatState n source P KemSK) (same : piR direction position leftBefore = piR direction position rightBefore)
    (leftSession rightSession : PqxdhDeploymentSecrecy.TestState)
    (leftPresent : leftBefore.1.1.ledger.ledger.test = some leftSession) (rightPresent : rightBefore.1.1.ledger.ledger.test = some rightSession)
    (leftOther : ¬PqxdhDeploymentSecrecy.SameSession cfg.setup.source.crypto codecP serverKid leftBefore.1.1.ledger.ledger.transcript leftSession.first handle)
    (rightOther : ¬PqxdhDeploymentSecrecy.SameSession cfg.setup.source.crypto codecP serverKid rightBefore.1.1.ledger.ledger.transcript rightSession.first handle) :
    Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.test handle left right)))).run leftBefore =ᵈ
      Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.test handle left right)))).run rightBefore := by
  rw [record_test_other_session_run cfg rootIndex target world stop direction position serverKid bounds bit handle left right admitted leftBefore leftSession leftPresent leftOther,
    record_test_other_session_run cfg rootIndex target world stop direction position serverKid bounds bit handle left right admitted rightBefore rightSession rightPresent rightOther]
  apply RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord.eq_dist
  exact congrArg (fun result => (pure result : ProbComp _)) (test_refusal_value_view direction position handle left right leftBefore rightBefore same)

omit primitive in
/-- Waiting for the first admitted test is determined by the kept first/count option, without consulting the erased bit. -/
theorem test_waiting_view (left right : StateG CellService.Handle source KemSK) (same : clientView left = clientView right) :
    left.ledger.ledger.test = none ↔ right.ledger.ledger.test = none := by
  have tests := (client_fields left right same).2.1
  cases leftPresent : left.ledger.ledger.test <;> cases rightPresent : right.ledger.ledger.test <;> simp_all

/-- Once an actual positive-count tested session exists, every later test has the same masked law even when the stored bits differ. -/
theorem test_after_masked_congr (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (leftBefore rightBefore : FlatState n source P KemSK) (same : piR direction position leftBefore = piR direction position rightBefore)
    (leftSession rightSession : PqxdhDeploymentSecrecy.TestState)
    (leftPresent : leftBefore.1.1.ledger.ledger.test = some leftSession) (rightPresent : rightBefore.1.1.ledger.ledger.test = some rightSession)
    (leftPositive : 1 ≤ leftSession.count) (rightPositive : 1 ≤ rightSession.count) :
    maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.test handle left right)))).run leftBefore =ᵈ
      maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.test handle left right)))).run rightBefore := by
  have clients := (piR_fields direction position leftBefore rightBefore same).1
  have gates := (test_sessions_view cfg.setup.source.crypto codecP serverKid handle leftBefore.1.1 rightBefore.1.1 clients
    leftSession rightSession leftPresent rightPresent).2.2
  by_cases admitted : PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)
  · by_cases linked : PqxdhDeploymentSecrecy.SameSession cfg.setup.source.crypto codecP serverKid leftBefore.1.1.ledger.ledger.transcript leftSession.first handle
    · exact (later_test_masked_none cfg rootIndex target world stop direction position serverKid bounds bit handle left right leftBefore leftSession
        leftPresent leftPositive admitted linked).trans
        (later_test_masked_none cfg rootIndex target world stop direction position serverKid bounds bit handle left right rightBefore rightSession
          rightPresent rightPositive admitted (gates.mp linked)).symm
    · exact (test_other_session_congr cfg rootIndex target world stop direction position serverKid bounds bit handle left right admitted
        leftBefore rightBefore same leftSession rightSession leftPresent rightPresent linked (fun present => linked (gates.mpr present))).map (maskOut badR)
  · exact (test_not_admitted_congr cfg rootIndex target world stop direction position serverKid bounds bit handle left right admitted
      leftBefore rightBefore same).map (maskOut badR)

section Initialized
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

/-- Actual initialized reachability supplies the positive stored counts internally for every later-test congruence. -/
theorem test_after_reachable_congr {R : Type} (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (bit : Bool) (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (leftBefore rightBefore : FlatState n source P KemSK)
    (leftReach : ReachR (recordFamily cfg rootIndex target world stop direction position serverKid bounds)
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial previous ready) leftBefore)
    (rightReach : ReachR (recordFamily cfg rootIndex target world stop direction position serverKid bounds)
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial previous ready) rightBefore)
    (same : piR direction position leftBefore = piR direction position rightBefore)
    (leftSession : PqxdhDeploymentSecrecy.TestState) (leftPresent : leftBefore.1.1.ledger.ledger.test = some leftSession) :
    maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.test handle left right)))).run leftBefore =ᵈ
      maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inr (.test handle left right)))).run rightBefore := by
  have clients := (piR_fields direction position leftBefore rightBefore same).1
  have leftPositive := reachable_initial_positive cfg rootIndex target world stop direction position serverKid bounds previous ready leftBefore leftReach
  have rightPositive := reachable_initial_positive cfg rootIndex target world stop direction position serverKid bounds previous ready rightBefore rightReach
  cases rightPresent : rightBefore.1.1.ledger.ledger.test with
  | none =>
      have absent := (test_waiting_view leftBefore.1.1 rightBefore.1.1 clients).mpr rightPresent
      rw [leftPresent] at absent
      cases absent
  | some rightSession =>
      exact test_after_masked_congr cfg rootIndex target world stop direction position serverKid bounds bit handle left right
        leftBefore rightBefore same leftSession rightSession leftPresent rightPresent (leftPositive leftSession leftPresent) (rightPositive rightSession rightPresent)

end Initialized
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.inner_secrecy_count_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.inner_secrecy_count_exact

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.inner_secrecy_count_exact includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.inner_secrecy_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.supported_state_interpretation,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_count_exact]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_secrecy_count_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_secrecy_count_exact

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_secrecy_count_exact includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.inner_secrecy_count_exact,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_result]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.later_test_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.later_test_bad

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.later_test_bad includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_secrecy_count_exact,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.bad_factors]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.supported_constant_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.supported_constant_law

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.supported_constant_law includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.map_support_congr,
  OracleComp.EvalDistEq.map_const]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.later_test_masked_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.later_test_masked_none

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.later_test_masked_none includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.later_test_bad,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.supported_constant_law]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_test_ledger_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_test_ledger_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_test_ledger_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.inner_secrecy_run]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_test_not_admitted_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_test_not_admitted_run


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_test_other_session_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_test_other_session_run


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_sessions_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_sessions_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_sessions_view includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftHiding.sameSession_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_fields]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_refusal_value_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_refusal_value_view


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_not_admitted_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_not_admitted_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_not_admitted_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_test_not_admitted_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_refusal_value_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_other_session_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_other_session_congr


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_waiting_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_waiting_view


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_after_masked_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_after_masked_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_after_masked_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_sessions_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.later_test_masked_none,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_other_session_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_not_admitted_congr]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_after_reachable_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_after_reachable_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_after_reachable_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.reachable_initial_positive,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_after_masked_congr]
