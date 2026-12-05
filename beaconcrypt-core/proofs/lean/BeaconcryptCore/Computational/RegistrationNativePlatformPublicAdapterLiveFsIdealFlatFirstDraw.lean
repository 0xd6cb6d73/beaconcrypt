-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase

/-! The first admitted test keeps its actual coin query and full deterministic coinNext update. Its decoded fair bit can therefore be exposed before the same complete send continuation, while every fixed-bit branch still performs the real coin query. The original source/native/low routing and all optional send effects are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (lowG scopeG)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (CoreState wordWith)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin (coinNext coin_neutral)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger (drawConst ledgerImplWith)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth

private theorem neutral_draw_bind {S A : Type}
    (implementation : QueryImpl PqxdhDeploymentInterface.Spec (StateT S ProbComp))
    (next : S → S)
    (neutral : ∀ before, (simulateQ implementation (PqxdhDeploymentSecrecy.coin 1)).run before =
      (fun value => (value, next before)) <$> ($ᵗ (Fin 2) : ProbComp (Fin 2)))
    (continuation : Bool → OracleComp PqxdhDeploymentInterface.Spec A) (before : S) :
    (simulateQ implementation (PqxdhDeploymentSecrecy.drawBit >>= continuation)).run before =ᵈ
      (($ᵗ Bool : ProbComp Bool) >>= fun bit =>
        (simulateQ implementation (drawConst bit >>= continuation)).run before) := by
  have lazyRun : (simulateQ implementation (PqxdhDeploymentSecrecy.drawBit >>= continuation)).run before =
      (($ᵗ (Fin 2) : ProbComp (Fin 2)) >>= fun value =>
        (simulateQ implementation (continuation (decide (value = 1)))).run (next before)) := by
    simp only [PqxdhDeploymentSecrecy.drawBit, simulateQ_bind, simulateQ_map,
      StateT.run_bind, StateT.run_map]
    rw [neutral before]
    simp only [bind_map_left, Functor.map_map]
  have fixedRun (bit : Bool) :
      (simulateQ implementation (drawConst bit >>= continuation)).run before =
      (($ᵗ (Fin 2) : ProbComp (Fin 2)) >>= fun _ =>
        (simulateQ implementation (continuation bit)).run (next before)) := by
    simp only [drawConst, simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map]
    rw [neutral before]
    simp only [bind_map_left, Functor.map_map]
  rw [lazyRun]
  have fair := RegistrationNativePlatformPublicAdapterLiveFsIdealFlatHoist.coin_bit_uniform.bind_left
    (fun bit => (simulateQ implementation (continuation bit)).run (next before))
  simp only [bind_map_left] at fair
  refine fair.trans ?_
  apply EvalDistEq.bind_right
  intro bit
  rw [fixedRun]
  exact (OracleComp.EvalDistEq.bind_const ($ᵗ (Fin 2))
    ((simulateQ implementation (continuation bit)).run (next before))).symm

private theorem mapped_run {J T A B : Type} {spec : OracleSpec J}
    (implementation : QueryImpl spec (StateT T ProbComp)) (f : A → B)
    (work : OracleComp spec A) (before : T) :
    (simulateQ implementation (f <$> work)).run before =
      (fun result => (f result.1, result.2)) <$> (simulateQ implementation work).run before := by
  rw [simulateQ_map, StateT.run_map]

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- The actual below-ledger legacy interpretation, with the original native embedding, low compiler and complete Word stack. -/
noncomputable def legacyWith
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope) :
    QueryImpl PqxdhDeploymentInterface.Spec
      (StateT (CoreState n source P KemSK (RandomState × Counts)) ProbComp) :=
  stack (lowG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope)
    (wordWith cfg rootIndex target world stop direction ordinal
      (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)) ∘ₛ
      (RegistrationNativePlatformPublicAdapterLedgerCompile.lower ∘ₛ RegistrationNativeLedger.legacyLift)

/-- The actual legacy/native/low composition supplies coin neutrality internally for every scope and full entering state. -/
theorem legacy_coin
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (before : CoreState n source P KemSK (RandomState × Counts)) :
    (simulateQ (legacyWith cfg rootIndex target world stop direction ordinal scope)
      (PqxdhDeploymentSecrecy.coin 1)).run before =
      (fun value => (value, coinNext before)) <$> ($ᵗ (Fin 2) : ProbComp (Fin 2)) := by
  simp only [legacyWith, QueryImpl.simulateQ_compose]
  exact coin_neutral cfg rootIndex target world stop direction ordinal scope before

local notation "codecP" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

/-- The first admitted legacy test exposes a fair bit through the same actual lower interpreter and send continuation. -/
theorem legacy_first_fire
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (handle : PqxdhDeploymentInterface.Handle) (left right : Pqxdh.Bytes)
    (before : PqxdhDeploymentSecrecy.Ledger)
    (lowerBefore : CoreState n source P KemSK (RandomState × Counts))
    (waiting : before.test = none) (allowed : PqxdhDeploymentSecrecy.Admissible left right) :
    (simulateQ (legacyWith cfg rootIndex target world stop direction ordinal scope)
      ((ledgerImplWith PqxdhDeploymentSecrecy.drawBit cfg.setup.source.crypto codecP serverKid bounds
        (.inr (.test handle left right))).run before)).run lowerBefore =ᵈ
      (($ᵗ Bool : ProbComp Bool) >>= fun bit =>
        (simulateQ (legacyWith cfg rootIndex target world stop direction ordinal scope)
          ((ledgerImplWith (drawConst bit) cfg.setup.source.crypto codecP serverKid bounds
            (.inr (.test handle left right))).run before)).run lowerBefore) := by
  simp only [ledgerImplWith, StateT.run, ite_eq_left allowed, waiting]
  exact neutral_draw_bind (legacyWith cfg rootIndex target world stop direction ordinal scope) coinNext
    (legacy_coin cfg rootIndex target world stop direction ordinal scope) _ lowerBefore

/-- The actual test rejoin installs its returned legacy ledger and appends the same native entry into the reached full client. -/
def testPost (before : CoreState n source P KemSK (RandomState × Counts))
    (handle : PqxdhDeploymentInterface.Handle) (left right : Pqxdh.Bytes)
    (result : (Option RawCtxSourceSend.Encrypted × PqxdhDeploymentSecrecy.Ledger) ×
      CoreState n source P KemSK (RandomState × Counts)) :
    Option RawCtxSourceSend.Encrypted × CoreState n source P KemSK (RandomState × Counts) :=
  (result.1.1, ({ result.2.1 with ledger := ⟨result.1.2,
    before.1.ledger.transcript ++ [⟨.inr (.test handle left right), result.1.1⟩]⟩ }, result.2.2))

/-- The complete original counted test has exactly the original native/low interpretation and same-current-state rejoin. -/
theorem inner_test_run (draw : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (before : CoreState n source P KemSK (RandomState × Counts)) :
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.innerFlat
      cfg rootIndex target world stop direction ordinal draw serverKid bounds
      (.inl (.inr (.test handle left right)))).run before =
      testPost before handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right) <$>
        (simulateQ (legacyWith cfg rootIndex target world stop direction ordinal
          (scopeG (.inr (.test handle left right)) before.1))
          ((ledgerImplWith draw cfg.setup.source.crypto codecP serverKid bounds
            (.inr (.test handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)))).run
              before.1.ledger.ledger)).run before := by
  change (stack (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith draw
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto serverKid bounds)
    (wordWith cfg rootIndex target world stop direction ordinal
      (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto))
    (.inr (.test handle left right))).run before = _
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.secrecy_run]
  exact (congrArg (fun work => (fun result :
      (Option RawCtxSourceSend.Encrypted × RegistrationNativeLedger.State) ×
        CoreState n source P KemSK (RandomState × Counts) =>
      (result.1.1, ({ result.2.1 with ledger := result.1.2 }, result.2.2))) <$> work)
    (mapped_run (stack
      (lowG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
        (scopeG (.inr (.test handle left right)) before.1))
      (wordWith cfg rootIndex target world stop direction ordinal
        (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)))
      (fun result : Option RawCtxSourceSend.Encrypted × PqxdhDeploymentSecrecy.Ledger =>
        (result.1, RegistrationNativeLedger.State.mk result.2
          (before.1.ledger.transcript ++ [⟨.inr (.test handle
            (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)), result.1⟩])))
      (simulateQ (RegistrationNativePlatformPublicAdapterLedgerCompile.lower ∘ₛ RegistrationNativeLedger.legacyLift)
        ((ledgerImplWith draw cfg.setup.source.crypto codecP serverKid bounds (.inr (.test handle
          (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)))).run before.1.ledger.ledger))
      before)).trans (by
        rw [Functor.map_map, ← QueryImpl.simulateQ_compose])

/-- The full actual counted first test exposes the fair bit and keeps its native ledger, complete client and all lower effects. -/
theorem inner_test_fire (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (before : CoreState n source P KemSK (RandomState × Counts))
    (waiting : before.1.ledger.ledger.test = none)
    (allowed : PqxdhDeploymentSecrecy.Admissible
      (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)) :
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.innerFlat
      cfg rootIndex target world stop direction ordinal PqxdhDeploymentSecrecy.drawBit serverKid bounds
      (.inl (.inr (.test handle left right)))).run before =ᵈ
      (($ᵗ Bool : ProbComp Bool) >>= fun bit =>
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.innerFlat
          cfg rootIndex target world stop direction ordinal (drawConst bit) serverKid bounds
          (.inl (.inr (.test handle left right)))).run before) := by
  simp only [inner_test_run]
  have step := legacy_first_fire cfg rootIndex target world stop direction ordinal
    (scopeG (.inr (.test handle left right)) before.1) serverKid bounds handle
    (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)
    before.1.ledger.ledger before waiting allowed
  have mapped := step.bind_left (fun result => pure
    (testPost before handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right) result))
  simp only [bind_pure_comp, map_bind] at mapped
  exact mapped

/-- The actual public first/trigger conditions select exactly the admitted test law; every other command is impossible here. -/
theorem inner_fire (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Domain)
    (before : CoreState n source P KemSK (RandomState × Counts))
    (waiting : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.first before = true)
    (fired : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger query before = true) :
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.innerFlat
      cfg rootIndex target world stop direction ordinal PqxdhDeploymentSecrecy.drawBit serverKid bounds query).run before =ᵈ
      (($ᵗ Bool : ProbComp Bool) >>= fun bit =>
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.innerFlat
          cfg rootIndex target world stop direction ordinal (drawConst bit) serverKid bounds query).run before) := by
  cases query with
  | inr request =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger] at fired
      cases fired
  | inl publicQuery =>
      cases publicQuery with
      | inl core =>
          simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger] at fired
          cases fired
      | inr secrecy =>
          cases secrecy with
          | fresh handle length =>
              simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger] at fired
              cases fired
          | test handle left right =>
              have empty : before.1.ledger.ledger.test = none := by
                cases phase : before.1.ledger.ledger.test with
                | none => rfl
                | some session =>
                    simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.first,
                      phase, Option.isNone_some] at waiting
                    cases waiting
              have allowed : PqxdhDeploymentSecrecy.Admissible
                  (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right) :=
                of_decide_eq_true fired
              exact inner_test_fire cfg rootIndex target world stop direction ordinal
                serverKid bounds handle left right before empty allowed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacy_coin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacy_coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacy_first_fire' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacy_first_fire

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.testPost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.testPost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.inner_test_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.inner_test_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.inner_test_fire' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.inner_test_fire

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.inner_fire' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.inner_fire

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacyWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.wordWith, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLedgerCompile.lower]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacy_coin includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin.coin_neutral]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacy_first_fire includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacy_coin, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatHoist.coin_bit_uniform]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.testPost excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.inner_test_run includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.secrecy_run]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.inner_test_fire includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.legacy_first_fire, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.inner_test_run]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.inner_fire includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.inner_test_fire]
