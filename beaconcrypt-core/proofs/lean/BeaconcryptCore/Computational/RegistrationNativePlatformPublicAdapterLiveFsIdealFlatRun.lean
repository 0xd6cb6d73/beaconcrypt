-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun

/-! The original random endpoint is flattened with its actual known-key reduction and random-receive states retained. Ambient startup samples preserve those complete lower states. The public result marginal and probing law erase only the named lower coordinates; they do not assert unchanged final state after probes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun
open AdaptiveCtxDynamicKnownKeys (Spec ReductionState initialReduction)
open AdaptiveCtxReceive (RawDecoder ReceiveState initialState)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts countCtx countStamp_coin)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_run stack_apply)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

abbrev RandomState := ReductionState × ReceiveState

/-- The actual reduction and random replay source, retaining both reached states. -/
noncomputable def randomCtx (decode : RawDecoder) (crypto : Pqxdh.Crypto) :
    QueryImpl Spec (StateT RandomState ProbComp) :=
  stack (AdaptiveCtxDynamicKnownKeys.reductionImpl crypto) (PqxdhRecordLiftCtxRandom.randomReplayImpl decode)

/-- Both original endpoint erasures are exactly the result marginal of the same flattened run. -/
theorem R_flat (decode : RawDecoder) (crypto : Pqxdh.Crypto) {A : Type}
    (program : OracleComp Spec A) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.R decode crypto program =
      Prod.fst <$> (simulateQ (randomCtx decode crypto) program).run (initialReduction, initialState) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.R AdaptiveCtxDynamicKnownKeys.wrapped
  rw [simulateQ_map, StateT.run_map, Functor.map_map,
    OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  simp only [Functor.map_map]
  rfl

/-- A real ambient coin retains every actual reduction and random-receive field. -/
theorem random_coin (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (coin : unifSpec.Domain) (before : RandomState) :
    (randomCtx decode crypto (.inl (.inl (.inl coin)))).run before =
      (fun value => (value, before)) <$> (unifSpec.query coin : ProbComp _) := by
  rcases before with ⟨reduction, received⟩
  unfold randomCtx
  rw [stack_apply]
  have lowered :
      (AdaptiveCtxDynamicKnownKeys.reductionImpl crypto (.inl (.inl (.inl coin)))).run reduction =
        (fun answer => (answer, reduction)) <$>
          (AdaptiveCtxReceive.ReceiveSpec.query (.inl (.inl coin)) :
            OracleComp AdaptiveCtxReceive.ReceiveSpec _) := rfl
  rw [lowered, simulateQ_map, simulateQ_spec_query, StateT.run_map]
  simp only [PqxdhRecordLiftCtxRandom.randomReplayImpl, StateT.run, bind_pure_comp, Functor.map_map]

/-- The actual adaptive startup sampler keeps its same result and both entire lower states. -/
theorem random_sample (decode : RawDecoder) (crypto : Pqxdh.Crypto) {A : Type}
    (program : ProbComp A) (before : RandomState) :
    (simulateQ (randomCtx decode crypto) (Sampling.sample program)).run before =
      (fun value => (value, before)) <$> program := by
  induction program using OracleComp.inductionOn generalizing before with
  | pure value => simp only [Sampling.sample, simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
      simp only [Sampling.sample, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, Sampling.coin]
      rw [random_coin]
      simp only [bind_map_left, map_bind]
      exact bind_congr (fun value => ih value before)

/-- The CTX-class counters wrap the same actual flattened random source. -/
noncomputable def countedCtx (decode : RawDecoder) (crypto : Pqxdh.Crypto) :
    QueryImpl Spec (StateT (RandomState × Counts) ProbComp) := countCtx (randomCtx decode crypto)

/-- Coins leave the counters untouched as well as both complete lower states. -/
theorem counted_coin (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (coin : unifSpec.Domain) (before : RandomState × Counts) :
    (countedCtx decode crypto (.inl (.inl (.inl coin)))).run before =
      (fun value => (value, before)) <$> (unifSpec.query coin : ProbComp _) := by
  unfold countedCtx countCtx
  change (fun result => (result.1, (result.2,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.countStamp (.inl (.inl (.inl coin))) before.2))) <$>
    (randomCtx decode crypto (.inl (.inl (.inl coin)))).run before.1 = _
  rw [random_coin, countStamp_coin]
  rfl

/-- Dropping the counter and lower interpreter states recovers the original entire client result. -/
theorem counted_R (decode : RawDecoder) (crypto : Pqxdh.Crypto) {A : Type}
    (program : OracleComp Spec A) :
    Prod.fst <$> (simulateQ (countedCtx decode crypto) program).run
      ((initialReduction, initialState), (0, 0)) =
      RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.R decode crypto program := by
  rw [R_flat]
  have erase := RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.count_program
    (randomCtx decode crypto) program ((initialReduction, initialState), (0, 0))
  simpa only [countedCtx, Functor.map_map, Prod.map, id_eq] using congrArg (fun work => Prod.fst <$> work) erase

/-- Appending the actual candidate probes leaves the original result distribution unchanged. -/
theorem R_probing (decode : RawDecoder) (crypto : Pqxdh.Crypto) {A : Type}
    (program : OracleComp Spec A) (candidates : A → List CtxRomAuth.CtxKey) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.R decode crypto
      (RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing program candidates) =ᵈ
      RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.R decode crypto program := by
  rw [R_flat, R_flat]
  exact EvalDistEq.of_evalDist_eq
    (RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probe_marginal
      (randomCtx decode crypto) (initialReduction, initialState) program candidates)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.RandomState' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.RandomState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.randomCtx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.randomCtx

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.R_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.R_flat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.random_coin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.random_coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.random_sample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.random_sample

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.countedCtx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.countedCtx

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.counted_coin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.counted_coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.counted_R' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.counted_R

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.R_probing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.R_probing

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.RandomState excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.randomCtx includes [BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys.reductionImpl, BeaconcryptCore.Computational.PqxdhRecordLiftCtxRandom.randomReplayImpl]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.R_flat includes [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.random_coin includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.random_sample includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.random_coin]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.countedCtx includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.countCtx]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.counted_coin includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.random_coin, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.countStamp_coin]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.counted_R includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.R_flat, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.count_program]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.R_probing includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.R_flat, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probe_marginal]
