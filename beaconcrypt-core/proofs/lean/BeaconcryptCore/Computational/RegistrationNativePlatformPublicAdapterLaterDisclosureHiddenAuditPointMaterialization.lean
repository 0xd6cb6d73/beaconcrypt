-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditSourceWhole

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Transport assigned-kernel realization through the actual memoized point sampler, retaining concrete full-output overflow. The eager material/seed tables remain independent of World seed completion. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot WorldSpec coinLift)
open RegistrationNativeG3GuardedMaterializedWorld (realize)
variable {n : Nat}

/-- The assigned-kernel realization acts only on original World queries, leaving actual named full-output misses untouched. -/
noncomputable def pointRealize (seeds : Slot n → PqxdhRecordLiftSeed.Seed) :
    QueryImpl (EntryWorldPointSpec n) (OracleComp (EntryWorldPointSpec n))
  | .inl query => simulateQ entryWorldOriginal (realize seeds query)
  | .inr point => (EntryWorldPointSpec n).query (.inr point)

private theorem realize_coins {A : Type} (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (work : ProbComp A) :
    simulateQ (realize seeds) (simulateQ coinLift work) = simulateQ coinLift work := by
  rw [← QueryImpl.simulateQ_compose]
  rfl

private theorem lazy_realize_query (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (query : (EntryWorldPointSpec n).Domain) (before : EntryPointAux n) :
    (simulateQ entryWorldLazy (pointRealize seeds query)).run before =
      simulateQ (realize seeds) ((entryWorldLazy query).run before) := by
  rcases query with query | point
  · simp only [pointRealize, entry_world_original_lazy, entryWorldLazy, StateT.run_lift, bind_pure_comp,
      simulateQ_map, simulateQ_spec_query]
  · simp only [pointRealize, simulateQ_spec_query, entryWorldLazy, StateT.run]
    exact (realize_coins seeds _).symm

/-- Realization commutes with the complete lazy point sampler, retaining the actual allocator/cache and every concrete overflow draw. -/
theorem point_lazy_realize {A : Type} (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (work : OracleComp (EntryWorldPointSpec n) A) (before : EntryPointAux n) :
    (simulateQ entryWorldLazy (simulateQ (pointRealize seeds) work)).run before =
      simulateQ (realize seeds) ((simulateQ entryWorldLazy work).run before) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [lazy_realize_query]
    apply bind_congr
    intro result
    exact ih result.1 result.2

private theorem fixed_realize_query (outputs : RegistrationNativeG3FirstTouch.Table n)
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (query : (EntryWorldPointSpec n).Domain)
    (before : RegistrationNativeG3FirstTouch.Alloc n) :
    (simulateQ (entryWorldFixed outputs) (pointRealize seeds query)).run before =
      simulateQ (realize seeds) ((entryWorldFixed outputs query).run before) := by
  rcases query with query | point
  · simp only [pointRealize, entry_world_original_fixed, entryWorldFixed, StateT.run_lift, bind_pure_comp,
      simulateQ_map, simulateQ_spec_query]
  · simp only [pointRealize, simulateQ_spec_query, entryWorldFixed, StateT.run]
    exact (realize_coins seeds _).symm

/-- Realization commutes with any fixed full-output table, including its unchanged concrete overflow fallback. -/
theorem point_fixed_realize {A : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (work : OracleComp (EntryWorldPointSpec n) A)
    (before : RegistrationNativeG3FirstTouch.Alloc n) :
    fixedPointRun outputs (simulateQ (pointRealize seeds) work) before =
      simulateQ (realize seeds) (fixedPointRun outputs work before) := by
  unfold fixedPointRun
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [fixed_realize_query]
    apply bind_congr
    intro result
    exact ih result.1 result.2

private theorem metric_lazy_drop {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (EntryWorldPointSpec n) A)
    (aux : EntryPointAux n) (before : PqxdhRecordLiftWorld.State n) :
    Prod.map id RegistrationNativeG3MetricWorld.mask <$>
        (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
          (Prod.fst <$> (simulateQ entryWorldLazy work).run aux)).run before =
      Prod.fst <$> (simulateQ RegistrationNativeG3FirstTouch.lazySlots
        ((simulateQ (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route)) work).run
          (RegistrationNativeG3MetricWorld.mask before))).run aux := by
  have mapped := congrArg (fun run => Prod.fst <$> run)
    (entry_world_point_metric_lazy setup codec route work aux before)
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] using mapped

/-- Any complete point program with its actual external memo admits the eager full-output table law. It retains the whole client return; accounting is masked explicitly and overflow still draws a full output. -/
theorem point_lazy_fixed_masked_law {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (EntryWorldPointSpec n) A)
    (allocator : RegistrationNativeG3FirstTouch.Alloc n) (before : PqxdhRecordLiftWorld.State n) :
    LazyOracleDiscard.LawEq
      (Prod.map id RegistrationNativeG3MetricWorld.mask <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
          (Prod.fst <$> (simulateQ entryWorldLazy work).run (allocator, ∅))).run before)
      (do let outputs ← $ᵗ RegistrationNativeG3FirstTouch.Table n
          Prod.map id RegistrationNativeG3MetricWorld.mask <$>
            (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
              (Prod.fst <$> fixedPointRun outputs work allocator)).run before) := by
  have first : Prod.map id RegistrationNativeG3MetricWorld.mask <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (Prod.fst <$> (simulateQ entryWorldLazy work).run (allocator, ∅))).run before =
      Prod.fst <$> RegistrationNativeG3FirstTouchEager.lazyRun
        ((simulateQ (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route)) work).run
          (RegistrationNativeG3MetricWorld.mask before)) allocator ∅ := by
    calc
      _ = (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
        (Prod.fst <$> (simulateQ entryWorldLazy work).run (allocator, ∅))).run
          (RegistrationNativeG3MetricWorld.mask before) :=
        RegistrationNativeG3MetricWorld.program_source setup codec route _ before
      _ = Prod.map id RegistrationNativeG3MetricWorld.mask <$>
        (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
          (Prod.fst <$> (simulateQ entryWorldLazy work).run (allocator, ∅))).run before :=
        (RegistrationNativeG3MetricWorld.handler_program_mask setup codec route _ before).symm
      _ = _ := by
        simpa only [RegistrationNativeG3FirstTouchEager.lazyRun, Functor.map_map, Prod.map_def, id_eq] using
          metric_lazy_drop setup codec route work (allocator, ∅) before
  rw [first]
  have eager := LazyOracleDiscard.LawEq.map Prod.fst (RegistrationNativeG3FirstTouchEager.cached_eager
    ((simulateQ (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route)) work).run
      (RegistrationNativeG3MetricWorld.mask before)) allocator (∅ : RegistrationNativeG3FirstTouch.Cache n))
  simp only [map_bind, OracleComp.completeTable_empty] at eager
  apply eager.trans (LazyOracleDiscard.LawEq.of_eq ?_)
  apply bind_congr
  intro outputs
  exact entry_world_fixed_source outputs setup codec route work allocator before

/-- Dropping only the outer accounting carrier gives the same complete client return under the eager fixed table. No capacity, freshness or final-state measurability premise is added. -/
theorem point_lazy_fixed_value_law {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (EntryWorldPointSpec n) A)
    (allocator : RegistrationNativeG3FirstTouch.Alloc n) (before : PqxdhRecordLiftWorld.State n) :
    LazyOracleDiscard.LawEq
      ((simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (Prod.fst <$> (simulateQ entryWorldLazy work).run (allocator, ∅))).run' before)
      (do let outputs ← $ᵗ RegistrationNativeG3FirstTouch.Table n
          (fun result => result.1.1) <$> fixedWorldRun (RegistrationNativeG3MetricWorld.handler setup codec route)
            outputs work allocator before) := by
  have actual := (point_lazy_fixed_masked_law setup codec route work allocator before).map Prod.fst
  simpa only [StateT.run'_eq, fixedWorldRun, fixedPointRun, map_bind, simulateQ_map, StateT.run_map,
    Functor.map_map, Prod.map_def, id_eq] using actual

/-- Fixed assigned-kernel realization can be interpreted on either side of the original point/World boundary, retaining the whole return and both state coordinates. -/
theorem fixed_world_realize {A World : Type}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp)) (outputs : RegistrationNativeG3FirstTouch.Table n)
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (work : OracleComp (EntryWorldPointSpec n) A)
    (allocator : RegistrationNativeG3FirstTouch.Alloc n) (before : World) :
    fixedWorldRun world outputs (simulateQ (pointRealize seeds) work) allocator before =
      fixedWorldRun (world ∘ₛ realize seeds) outputs work allocator before := by
  have actual := congrArg (fun computation => (simulateQ world computation).run before)
    (point_fixed_realize outputs seeds work allocator)
  simpa only [fixedWorldRun, fixedPointRun, ← QueryImpl.simulateQ_compose] using actual

/-- The actual assigned-known source has the same eager point-table law. Realization changes installation references only; all named outputs and overflow answers retain their original distribution. -/
theorem point_realized_fixed_value_law {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (work : OracleComp (EntryWorldPointSpec n) A) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (before : PqxdhRecordLiftWorld.State n) :
    LazyOracleDiscard.LawEq
      ((simulateQ (CborRecordWorldSimulation.guarded setup codec route ∘ₛ realize seeds)
        (Prod.fst <$> (simulateQ entryWorldLazy work).run (allocator, ∅))).run' before)
      (do let outputs ← $ᵗ RegistrationNativeG3FirstTouch.Table n
          (fun result => result.1.1) <$> fixedWorldRun
            (RegistrationNativeG3MetricWorld.handler setup codec route ∘ₛ realize seeds) outputs work allocator before) := by
  have actual := point_lazy_fixed_value_law setup codec route (simulateQ (pointRealize seeds) work) allocator before
  rw [point_lazy_realize] at actual
  simpa only [fixed_world_realize, StateT.run'_eq, simulateQ_map,
    StateT.run_map, ← QueryImpl.simulateQ_compose] using actual

section Client
open AdapterPublicWrapperRequestMonad
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
variable {ι KemSK P E R Error Value Out : Type} {base : OracleSpec ι} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (_root_.BeaconcryptCore.Refinement.AdapterPublicWrapperRustT.RustT ProbComp)]
variable [originalCrypto : CryptoOperations (_root_.BeaconcryptCore.Refinement.AdapterPublicWrapperRustT.RustT ProbComp)]
variable [originalLocal : LocalOperations (_root_.BeaconcryptCore.Refinement.AdapterPublicWrapperRustT.RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (_root_.BeaconcryptCore.Refinement.AdapterPublicWrapperRustT.RustT (StateT P ProbComp))]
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
/-- The complete original decorated client has its exact full-return fixed-table law. Only the private allocator and the outer accounting carrier are projected away. -/
theorem ghost_point_fixed_value_law {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) (before : PqxdhRecordLiftWorld.State n) :
    LazyOracleDiscard.LawEq
      ((simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (ghostWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden) target)).run' before)
      (do let outputs ← $ᵗ RegistrationNativeG3FirstTouch.Table n
          (fun result => result.1.1) <$> fixedWorldRun (RegistrationNativeG3MetricWorld.handler setup codec route)
            outputs (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)
            PqxdhRegistrationJointKemSecondEntry.emptyAlloc before) := by
  have actual := point_lazy_fixed_value_law setup codec route
    (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)
    PqxdhRegistrationJointKemSecondEntry.emptyAlloc before
  rw [ghost_point_work_lazy] at actual
  exact actual

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Independent material/seed tables preserve the entire original decorated client return under the fixed sampler, including its actual log and source state. -/
theorem ghost_point_fixed_value_split {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) (before : PqxdhRecordLiftWorld.State n) :
    LazyOracleDiscard.LawEq
      ((simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (ghostWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden) target)).run' before)
      (do let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable n
          let seeds ← $ᵗ RegistrationNativeG3Tables.SeedTable n
          (fun result => result.1.1) <$> fixedWorldRun (RegistrationNativeG3MetricWorld.handler setup codec route)
            (RegistrationNativeG3Tables.join materials seeds)
            (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)
            PqxdhRegistrationJointKemSecondEntry.emptyAlloc before) :=
  (ghost_point_fixed_value_law configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    codec route hidden target before).trans (RegistrationNativeG3Tables.uniform_tables _)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The assigned-known materialized original client has the full-return fixed-table law, with its independent output material/seed draw kept separate from the assigned World seed table. -/
theorem ghost_realized_fixed_value_split {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (target : Fin budget.accept × Fin budget.capacity)
    (before : PqxdhRecordLiftWorld.State n) :
    LazyOracleDiscard.LawEq
      ((simulateQ (CborRecordWorldSimulation.guarded setup codec route ∘ₛ realize seeds)
        (ghostWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) target)).run' before)
      (do let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable n
          let entrySeeds ← $ᵗ RegistrationNativeG3Tables.SeedTable n
          (fun result => result.1.1) <$> fixedWorldRun
            (RegistrationNativeG3MetricWorld.handler setup codec route ∘ₛ realize seeds)
            (RegistrationNativeG3Tables.join materials entrySeeds)
            (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId true target)
            PqxdhRegistrationJointKemSecondEntry.emptyAlloc before) := by
  have actual := point_realized_fixed_value_law setup codec route seeds
    (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId true target)
    PqxdhRegistrationJointKemSecondEntry.emptyAlloc before
  rw [ghost_point_work_lazy] at actual
  exact actual.trans (RegistrationNativeG3Tables.uniform_tables _)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The assigned-known hidden source becomes the exact known fixed source after replacing only unused output seed halves. This retains the original rendering frame and actual log and drops only an independent unused table draw. -/
theorem ghost_realized_aligned_frame_law {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (target : Fin budget.accept × Fin budget.capacity)
    (before : PqxdhRecordLiftWorld.State n) :
    LazyOracleDiscard.LawEq
      (decoratedFrame <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route ∘ₛ realize seeds)
          (ghostWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId
            (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) target)).run' before)
      (do let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable n
          (fun result => decoratedFrame result.1.1) <$> fixedWorldRun (RegistrationNativeG3MetricWorld.handler setup codec route)
            (RegistrationNativeG3Tables.join materials seeds)
            (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId false target)
            PqxdhRegistrationJointKemSecondEntry.emptyAlloc before) := by
  have actual := (ghost_realized_fixed_value_split configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    codec route seeds target before).map decoratedFrame
  simp only [map_bind, Functor.map_map] at actual
  apply actual.trans
  apply LazyOracleDiscard.LawEq.bind (LazyOracleDiscard.LawEq.refl _)
  intro materials
  apply LazyOracleDiscard.LawEq.trans
    (LazyOracleDiscard.LawEq.bind (LazyOracleDiscard.LawEq.refl _) ?_)
    (LazyOracleDiscard.lawEq_drop _ _)
  intro entrySeeds
  have material : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput
      (RegistrationNativeG3Tables.join materials entrySeeds slot)).1 =
      (PqxdhDeploymentHiddenLayout.splitOutput (RegistrationNativeG3Tables.join materials seeds slot)).1 := by
    intro slot
    simp only [RegistrationNativeG3Tables.split_join]
  have aligned : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput
      (RegistrationNativeG3Tables.join materials seeds slot)).2 = seeds slot := by
    intro slot
    simp only [RegistrationNativeG3Tables.split_join]
  apply (ghost_fixed_client_frame_law configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    (RegistrationNativeG3MetricWorld.handler setup codec route ∘ₛ realize seeds)
    (RegistrationNativeG3Tables.join materials entrySeeds) (RegistrationNativeG3Tables.join materials seeds)
    material target before).trans
  apply LazyOracleDiscard.LawEq.of_eq
  exact congrArg (fun computation => (fun result => decoratedFrame result.1.1) <$> computation)
    (ghost_fixed_client_seed_source configuration bounds first second budget previous ensureInit identityIndex serverKeyId
      (RegistrationNativeG3MetricWorld.handler setup codec route) (RegistrationNativeG3Tables.join materials seeds)
      seeds aligned target before)

end Client
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.pointRealize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.pointRealize

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.pointRealize includes [BeaconcryptCore.Computational.RegistrationNativeG3GuardedMaterializedWorld.realize]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_lazy_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_lazy_realize

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_lazy_realize includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_original_lazy]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_fixed_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_fixed_realize

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_fixed_realize includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_original_fixed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_lazy_fixed_masked_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_lazy_fixed_masked_law

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_lazy_fixed_masked_law includes [BeaconcryptCore.Computational.RegistrationNativeG3FirstTouchEager.cached_eager]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_lazy_fixed_value_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_lazy_fixed_value_law

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_lazy_fixed_value_law includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_lazy_fixed_masked_law]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_world_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_world_realize

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_world_realize includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_fixed_realize]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_realized_fixed_value_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_realized_fixed_value_law

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_realized_fixed_value_law includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_lazy_fixed_value_law]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_fixed_value_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_fixed_value_law

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_fixed_value_law includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_lazy_fixed_value_law]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_fixed_value_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_fixed_value_split

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_fixed_value_split includes [BeaconcryptCore.Computational.RegistrationNativeG3Tables.uniform_tables]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_realized_fixed_value_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_realized_fixed_value_split

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_realized_fixed_value_split includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_realized_fixed_value_law]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_realized_aligned_frame_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_realized_aligned_frame_law

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_realized_aligned_frame_law includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_client_frame_law]
