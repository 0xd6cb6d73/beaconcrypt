-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditEntryPointFixed

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! Fixed full-output tables retain their actual allocator while the original World executes. The interchange law explicitly masks only the established accounting coordinates; it preserves full client results, semantic World and concrete overflow. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (WorldSpec effectLift coinLift)
variable {n : Nat}

private theorem fixed_coins_world {A : Type} (work : ProbComp A) :
    simulateQ (effectLift (n := n)) (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins work) =
      simulateQ coinLift work := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins, ← QueryImpl.simulateQ_compose]
  congr 1

/-- The fixed named-miss service commutes with the literal restricted-to-World embedding on the entire allocator. -/
theorem entry_point_world_fixed {A : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : OracleComp (EntryPointSpec n) A) (before : RegistrationNativeG3FirstTouch.Alloc n) :
    (simulateQ (entryWorldFixed outputs) (simulateQ entryPointWorld work)).run before =
      simulateQ effectLift ((simulateQ (entryPointFixed outputs) work).run before) := by
  rw [← QueryImpl.simulateQ_compose]
  symm
  apply simulateQ_StateT_compose (entryPointFixed outputs) effectLift (entryWorldFixed outputs ∘ₛ entryPointWorld)
  intro query current
  rcases query with query | point
  · simp only [entryPointFixed, entryPointWorld, QueryImpl.apply_compose, simulateQ_spec_query, entryWorldFixed,
      StateT.run_lift, simulateQ_bind, simulateQ_pure]
    rfl
  · simp only [QueryImpl.apply_compose, entryPointWorld, simulateQ_spec_query, entryWorldFixed, entryPointFixed,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal, StateT.run]
    exact fixed_coins_world _

/-- Original restricted effects retain their complete reply and leave the fixed allocator unchanged. -/
theorem entry_point_fixed_env {A : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n A)
    (before : RegistrationNativeG3FirstTouch.Alloc n) :
    (simulateQ (entryPointFixed outputs) (simulateQ entryPointEnv work)).run before =
      (fun result => (result, before)) <$> work := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, entryPointEnv, entryPointFixed, StateT.run_bind,
      StateT.run_lift, bind_pure_comp, bind_map_left, map_bind]
    exact bind_congr fun reply => ih reply before

/-- Original World work retains every reply and the whole unchanged fixed allocator. -/
theorem entry_world_original_fixed {A : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : OracleComp (WorldSpec n) A) (before : RegistrationNativeG3FirstTouch.Alloc n) :
    (simulateQ (entryWorldFixed outputs) (simulateQ entryWorldOriginal work)).run before =
      (fun result => (result, before)) <$> work := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, entryWorldOriginal, entryWorldFixed, StateT.run_bind,
      StateT.run_lift, bind_pure_comp, bind_map_left, map_bind]
    exact bind_congr fun reply => ih reply before

/-- The full fixed restricted interpretation is the combined original state and allocator interpretation, for any adaptive controller. -/
theorem entry_fixed_nested {ι S A : Type} {spec : OracleSpec ι}
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n))))
    (work : OracleComp spec A) (before : S) (aux : RegistrationNativeG3FirstTouch.Alloc n) :
    (simulateQ (entryFixedHandler outputs impl) work).run (before, aux) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (entryPointFixed outputs) ((simulateQ impl work).run before)).run aux := by
  induction work using OracleComp.inductionOn generalizing before aux with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    have head : (entryFixedHandler outputs impl query).run (before, aux) =
        (fun result => (result.1.1, (result.1.2, result.2))) <$>
          (simulateQ (entryPointFixed outputs) ((impl query).run before)).run aux := rfl
    rw [head, bind_map_left]
    exact bind_congr fun result => ih result.1.1 result.1.2 result.2

/-- The complete fixed World interpretation carries the original full state beside the exact allocator. -/
noncomputable def entryWorldFixedHandler {ι S : Type} {spec : OracleSpec ι}
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT S (OracleComp (EntryWorldPointSpec n)))) :
    QueryImpl spec (StateT (S × RegistrationNativeG3FirstTouch.Alloc n) (OracleComp (WorldSpec n))) := fun query before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (entryWorldFixed outputs) ((impl query).run before.1)).run before.2

/-- The combined full-state fixed World handler is exactly the nested interpretation of the unchanged adaptive program. -/
theorem entry_world_fixed_nested {ι S A : Type} {spec : OracleSpec ι}
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT S (OracleComp (EntryWorldPointSpec n))))
    (work : OracleComp spec A) (before : S) (aux : RegistrationNativeG3FirstTouch.Alloc n) :
    (simulateQ (entryWorldFixedHandler outputs impl) work).run (before, aux) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (entryWorldFixed outputs) ((simulateQ impl work).run before)).run aux := by
  induction work using OracleComp.inductionOn generalizing before aux with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    have head : (entryWorldFixedHandler outputs impl query).run (before, aux) =
        (fun result => (result.1.1, (result.1.2, result.2))) <$>
          (simulateQ (entryWorldFixed outputs) ((impl query).run before)).run aux := rfl
    rw [head, bind_map_left]
    exact bind_congr fun result => ih result.1.1 result.1.2 result.2

/-- Fixed restricted callbacks commute with the original World embedding, retaining their entire state and allocator. -/
theorem entry_fixed_world_handler {ι S : Type} {spec : OracleSpec ι}
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n)))) (query : spec.Domain)
    (before : S) (aux : RegistrationNativeG3FirstTouch.Alloc n) :
    (entryWorldFixedHandler outputs (fun query => entryPointLiftWorld (impl query)) query).run (before, aux) =
      simulateQ effectLift ((entryFixedHandler outputs impl query).run (before, aux)) := by
  change (fun r => (r.1.1, (r.1.2, r.2))) <$>
      (simulateQ (entryWorldFixed outputs) (simulateQ entryPointWorld ((impl query).run before))).run aux =
    simulateQ effectLift ((fun r => (r.1.1, (r.1.2, r.2))) <$>
      (simulateQ (entryPointFixed outputs) ((impl query).run before)).run aux)
  rw [entry_point_world_fixed, simulateQ_map]

private theorem fixed_first_touch_coins (outputs : RegistrationNativeG3FirstTouch.Table n) {A : Type} (work : ProbComp A) (before : RegistrationNativeG3FirstTouch.Alloc n) :
    (simulateQ (RegistrationNativeG3FirstTouch.fixed outputs) (simulateQ entryWorldPointCoins work)).run before =
      (fun result => (result, before)) <$> work := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, entryWorldPointCoins, StateT.run_bind, map_bind]
    have head : ((RegistrationNativeG3FirstTouch.fixed outputs) (.inl query)).run before =
        (fun reply => (reply, before)) <$> (unifSpec.query query : ProbComp _) :=
      RegistrationNativeG3FirstTouch.fixed_coin outputs query before
    rw [head, bind_map_left]
    exact bind_congr fun reply => ih reply before

private theorem fixed_world_metric_coins {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : ProbComp A) (before : PqxdhRecordLiftWorld.State n) :
    Prod.map id RegistrationNativeG3MetricWorld.mask <$>
        (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route) (simulateQ coinLift work)).run before =
      (fun result => (result, RegistrationNativeG3MetricWorld.mask before)) <$> work := by
  calc
    _ = (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route) (simulateQ coinLift work)).run
        (RegistrationNativeG3MetricWorld.mask before) :=
      RegistrationNativeG3MetricWorld.handler_program_mask setup codec route (simulateQ coinLift work) before
    _ = _ := by
      have law := RegistrationNativeG3MetricCoins.program_source setup codec route work before
      have same : RegistrationNativeG3MetricCoins.program (n := n) work = simulateQ coinLift work := by
        rw [RegistrationNativeG3MetricCoins.program, ← QueryImpl.simulateQ_compose]
        congr 1
      rw [same] at law
      exact law

private theorem fixed_lift_nested {ι S T A : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT T ProbComp)) (work : OracleComp spec A) (before : S) (inner : T) :
    (simulateQ impl ((StateT.lift work : StateT S (OracleComp spec) A).run before)).run inner =
      (fun result => ((result.1, before), result.2)) <$> (simulateQ impl work).run inner := by
  simp only [StateT.run_lift, bind_pure_comp, simulateQ_map, StateT.run_map]

private theorem fixed_metric_lazy_step (outputs : RegistrationNativeG3FirstTouch.Table n) {ι KemSK Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : (EntryWorldPointSpec n).Domain)
    (aux : RegistrationNativeG3FirstTouch.Alloc n) (before : PqxdhRecordLiftWorld.State n) :
    Prod.map id (fun state : RegistrationNativeG3FirstTouch.Alloc n × PqxdhRecordLiftWorld.State n =>
      (RegistrationNativeG3MetricWorld.mask state.2, state.1)) <$>
        (((RegistrationNativeG3MetricWorld.handler setup codec route).mapStateTBase (entryWorldFixed outputs)).flattenStateT query).run
          (aux, before) =
      (((RegistrationNativeG3FirstTouch.fixed outputs).mapStateTBase
        (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route))).flattenStateT query).run
          (RegistrationNativeG3MetricWorld.mask before, aux) := by
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run, QueryImpl.flattenStateT_mapStateTBase_apply_run]
  rcases query with query | point
  · change Prod.map id (fun state : RegistrationNativeG3FirstTouch.Alloc n × PqxdhRecordLiftWorld.State n =>
        (RegistrationNativeG3MetricWorld.mask state.2, state.1)) <$>
      ((fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
          ((StateT.lift (OracleComp.lift ((WorldSpec n).query query)) :
            StateT (RegistrationNativeG3FirstTouch.Alloc n) (OracleComp (WorldSpec n)) _).run aux)).run before) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (RegistrationNativeG3FirstTouch.fixed outputs) (simulateQ entryWorldPointCoins
          ((RegistrationNativeG3MetricWorld.handler setup codec route query).run
            (RegistrationNativeG3MetricWorld.mask before)))).run aux
    rw [fixed_lift_nested, simulateQ_spec_query, fixed_first_touch_coins outputs]
    have law := congrArg (fun run => (fun result => (result.1, (result.2, aux))) <$> run)
      (RegistrationNativeG3MetricWorld.handler_mask setup codec route query before)
    simpa only [Functor.map_map, Prod.map, id_eq] using law
  · change Prod.map id (fun state : RegistrationNativeG3FirstTouch.Alloc n × PqxdhRecordLiftWorld.State n =>
        (RegistrationNativeG3MetricWorld.mask state.2, state.1)) <$>
      ((fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
          (simulateQ coinLift (((RegistrationNativeG3FirstTouch.fixed outputs) (.inr point)).run aux))).run before) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (RegistrationNativeG3FirstTouch.fixed outputs)
          ((StateT.lift (OracleComp.lift (RegistrationNativeG3FirstTouch.Spec.query (.inr point))) :
            StateT (PqxdhRecordLiftWorld.State n) (OracleComp RegistrationNativeG3FirstTouch.Spec) _).run
              (RegistrationNativeG3MetricWorld.mask before))).run aux
    rw [fixed_lift_nested, simulateQ_spec_query]
    have law := congrArg (fun run => (fun result => (result.1.1, (result.2, result.1.2))) <$> run)
      (fixed_world_metric_coins setup codec route (((RegistrationNativeG3FirstTouch.fixed outputs) (.inr point)).run aux) before)
    simpa only [Functor.map_map, Prod.map, id_eq] using law

/-- The fixed point sampler commutes with the actual normalized World on every adaptive program. The full allocator and semantic World are retained; only the named accounting fields are explicitly masked. -/
theorem entry_world_point_metric_fixed (outputs : RegistrationNativeG3FirstTouch.Table n) {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (EntryWorldPointSpec n) A)
    (aux : RegistrationNativeG3FirstTouch.Alloc n) (before : PqxdhRecordLiftWorld.State n) :
    (fun result => ((result.1.1, RegistrationNativeG3MetricWorld.mask result.2), result.1.2)) <$>
        (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
          ((simulateQ (entryWorldFixed outputs) work).run aux)).run before =
      (simulateQ (RegistrationNativeG3FirstTouch.fixed outputs)
        ((simulateQ (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route)) work).run
          (RegistrationNativeG3MetricWorld.mask before))).run aux := by
  have law := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (((RegistrationNativeG3MetricWorld.handler setup codec route).mapStateTBase (entryWorldFixed outputs)).flattenStateT)
    (((RegistrationNativeG3FirstTouch.fixed outputs).mapStateTBase
      (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route))).flattenStateT)
    (fun state : RegistrationNativeG3FirstTouch.Alloc n × PqxdhRecordLiftWorld.State n => (RegistrationNativeG3MetricWorld.mask state.2, state.1))
    (fun query current => fixed_metric_lazy_step outputs setup codec route query current.1 current.2) work (aux, before)
  have mapped := congrArg (fun run => (fun result => ((result.1, result.2.1), result.2.2)) <$> run) law
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT,
    OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  simpa only [Functor.map_map, Prod.map, id_eq] using mapped

/-- The eager continuation is exactly the original fixed World execution with only private allocation projected away and the accounting mask made explicit. -/
theorem entry_world_fixed_source {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (EntryWorldPointSpec n) A)
    (alloc : RegistrationNativeG3FirstTouch.Alloc n) (before : PqxdhRecordLiftWorld.State n) :
    Prod.fst <$> RegistrationNativeG3FirstTouchEager.fixedRun outputs
      ((simulateQ (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route)) work).run
        (RegistrationNativeG3MetricWorld.mask before)) alloc =
    Prod.map id RegistrationNativeG3MetricWorld.mask <$>
      (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
        (Prod.fst <$> (simulateQ (entryWorldFixed outputs) work).run alloc)).run before := by
  have mapped := congrArg (fun run => Prod.fst <$> run)
    (entry_world_point_metric_fixed outputs setup codec route work alloc before)
  simpa only [RegistrationNativeG3FirstTouchEager.fixedRun, simulateQ_map, StateT.run_map,
    Functor.map_map, Prod.map, id_eq] using mapped.symm

section Client
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
variable {ι KemSK P E R Error Value Out : Type} {base : OracleSpec ι} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete original client is the eager fixed-table World execution. Startup, Prepared draws, arbitrary adaptive first/post work and full concrete overflow remain in the same continuation. -/
theorem entry_point_work_fixed {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) (before : PqxdhRecordLiftWorld.State n) :
    LazyOracleDiscard.LawEq
      (Prod.map id RegistrationNativeG3MetricWorld.mask <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith (n := n) configuration bounds first second budget
            previous ensureInit identityIndex serverKeyId hidden target)).run before)
      (do let outputs ← $ᵗ RegistrationNativeG3FirstTouch.Table n
          Prod.map id RegistrationNativeG3MetricWorld.mask <$>
            (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
              (Prod.fst <$> (simulateQ (entryWorldFixed outputs)
                (entryPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)).run
                  PqxdhRegistrationJointKemSecondEntry.emptyAlloc)).run before) := by
  refine (entry_point_work_eager configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    codec route hidden target before).trans (LazyOracleDiscard.LawEq.of_eq ?_)
  apply bind_congr
  intro outputs
  exact entry_world_fixed_source outputs setup codec route _ _ before

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete original client has the independent material/seed tables beside the original fixed World program, with no external capacity or memo condition. -/
theorem entry_point_work_fixed_split {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) (before : PqxdhRecordLiftWorld.State n) :
    LazyOracleDiscard.LawEq
      (Prod.map id RegistrationNativeG3MetricWorld.mask <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith (n := n) configuration bounds first second budget
            previous ensureInit identityIndex serverKeyId hidden target)).run before)
      (do let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable n
          let seeds ← $ᵗ RegistrationNativeG3Tables.SeedTable n
          Prod.map id RegistrationNativeG3MetricWorld.mask <$>
            (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
              (Prod.fst <$> (simulateQ (entryWorldFixed (RegistrationNativeG3Tables.join materials seeds))
                (entryPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)).run
                  PqxdhRegistrationJointKemSecondEntry.emptyAlloc)).run before) :=
  (entry_point_work_fixed configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    codec route hidden target before).trans (RegistrationNativeG3Tables.uniform_tables _)

end Client

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_world_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_world_fixed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_world_fixed includes [simulateQ_StateT_compose]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_fixed_env' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_fixed_env

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_fixed_env includes [simulateQ_bind]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_original_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_original_fixed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_original_fixed includes [simulateQ_bind]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_nested' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_nested

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_nested includes [simulateQ_bind]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldFixedHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldFixedHandler

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldFixedHandler includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldFixed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_fixed_nested' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_fixed_nested

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_fixed_nested includes [simulateQ_bind]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_world_handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_world_handler

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_world_handler includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_world_fixed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_point_metric_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_point_metric_fixed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_point_metric_fixed includes [BeaconcryptCore.Computational.RegistrationNativeG3MetricWorld.handler_mask]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_fixed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_fixed_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_fixed_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_point_metric_fixed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_fixed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_fixed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_fixed_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_fixed_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_fixed_split

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_fixed_split includes [BeaconcryptCore.Computational.RegistrationNativeG3Tables.uniform_tables]
