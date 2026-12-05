-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditPointMaterialization

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Exact decorated known/hidden source equality. Independent full output tables and completed World seed tables are composed without a stopped game, probability loss or reconstructed log. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot WorldSpec)
open RegistrationNativeG3GuardedMaterializedWorld (realize)
open RegistrationNativeHiddenWorldInstall (view)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown (Log)
variable {n : Nat}

private theorem metric_value_source {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A)
    (before : PqxdhRecordLiftWorld.State n) :
    (simulateQ (CborRecordWorldSimulation.guarded setup codec route) work).run' before =
      (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route) work).run' before := by
  have actual := (RegistrationNativeG3MetricWorld.program_source setup codec route work before).trans
    (RegistrationNativeG3MetricWorld.handler_program_mask setup codec route work before).symm
  have projected := congrArg (fun distribution => Prod.fst <$> distribution) actual
  simpa only [StateT.run'_eq, Functor.map_map, Prod.map_def, id_eq] using projected

/-- An assigned-known World program ignores private seed/use input fields without discarding its actual client return. This is the existing full materialized-world projection, followed only by value projection. -/
theorem realized_world_input_value {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (work : OracleComp (WorldSpec n) A) (before : PqxdhRecordLiftWorld.State n) :
    (simulateQ (CborRecordWorldSimulation.guarded setup codec route ∘ₛ realize seeds) work).run' before =
      (simulateQ (CborRecordWorldSimulation.guarded setup codec route ∘ₛ realize seeds) work).run' (view before) := by
  have first := RegistrationNativeG3GuardedMaterializedWorldProgram.program_project setup codec route seeds work before
  have middle := RegistrationNativeG3GuardedMaterializedWorldProgram.tag_program_input setup codec route seeds
    (simulateQ RegistrationNativeG3Materialize.materialize work) before
  have last := RegistrationNativeG3GuardedMaterializedWorldProgram.program_project setup codec route seeds work (view before)
  have actual := congrArg (fun distribution => Prod.fst <$> distribution) (first.trans (middle.trans last.symm))
  simpa only [RegistrationNativeG3GuardedMaterializedWorld.source, StateT.run'_eq,
    Functor.map_map, Prod.map_def, id_eq] using actual

/-- The accounting-normalized assigned-known World has the same private seed/use input independence, retaining the complete actual client return. -/
theorem metric_realized_input_value {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (work : OracleComp (WorldSpec n) A) (before : PqxdhRecordLiftWorld.State n) :
    (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route ∘ₛ realize seeds) work).run' before =
      (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route ∘ₛ realize seeds) work).run' (view before) := by
  simp only [QueryImpl.simulateQ_compose, ← metric_value_source]
  simpa only [QueryImpl.simulateQ_compose] using realized_world_input_value setup codec route seeds work before

/-- Fixed assigned-known point execution preserves the complete result and allocator when private seed/use input fields are erased. -/
theorem fixed_realized_input_value {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (outputs : RegistrationNativeG3FirstTouch.Table n) (work : OracleComp (EntryWorldPointSpec n) A)
    (allocator : RegistrationNativeG3FirstTouch.Alloc n) (before : PqxdhRecordLiftWorld.State n) :
    (fun result => result.1.1) <$> fixedWorldRun (RegistrationNativeG3MetricWorld.handler setup codec route ∘ₛ realize seeds)
        outputs work allocator before =
      (fun result => result.1.1) <$> fixedWorldRun (RegistrationNativeG3MetricWorld.handler setup codec route ∘ₛ realize seeds)
        outputs work allocator (view before) := by
  have actual := congrArg (fun distribution => Prod.fst <$> distribution)
    (metric_realized_input_value setup codec route seeds (fixedPointRun outputs work allocator) before)
  simpa only [fixedWorldRun, fixedPointRun, StateT.run'_eq, Functor.map_map] using actual

/-- Internal public value/ledger and computed Ghost-slot observation of the original decorated outcome. This does not substitute physical hidden-slot presence. -/
def ghostSlotPublic {mlSource : RegistrationNativeMldsa.Source} {KemSK P Value : Type}
    (outcome : RegistrationNativeEntropyRun.Outcome
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.EA n mlSource KemSK P × Log n) Value) :
    Option (Value × RegistrationNativeLedger.State) × (PqxdhDeploymentInterface.Handle → Option (Slot n)) :=
  (outcome.map fun finished => finished.2.1,
    fun handle => match outcome with
      | none => none
      | some (_, _, state, log) => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostSlots state log handle)

/-- The computed Ghost slots read the final inFlight receipts and actual log only; erasing the source memo leaves them unchanged. -/
theorem ghost_slot_public_frame {mlSource : RegistrationNativeMldsa.Source} {KemSK P Value : Type}
    (outcome : RegistrationNativeEntropyRun.Outcome
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.EA n mlSource KemSK P × Log n) Value) :
    ghostSlotPublic (decoratedFrame outcome) = ghostSlotPublic outcome := by
  cases outcome <;> rfl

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
/-- The complete known fixed source is independent of the private completed World seed/use input. Assigned-graph and source correspondence are supplied internally from cold startup. -/
theorem ghost_known_completed_input_value {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (materials : RegistrationNativeG3Tables.MaterialTable n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (target : Fin budget.accept × Fin budget.capacity) :
    (fun result => result.1.1) <$> fixedWorldRun (RegistrationNativeG3MetricWorld.handler setup codec route)
      (RegistrationNativeG3Tables.join materials seeds)
      (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId false target)
      PqxdhRegistrationJointKemSecondEntry.emptyAlloc (completedAttempts seeds (initialAttempts n)).world =
    (fun result => result.1.1) <$> fixedWorldRun (RegistrationNativeG3MetricWorld.handler setup codec route)
      (RegistrationNativeG3Tables.join materials seeds)
      (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId false target)
      PqxdhRegistrationJointKemSecondEntry.emptyAlloc (initialAttempts n).world := by
  have aligned : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput
      (RegistrationNativeG3Tables.join materials seeds slot)).2 = seeds slot := by
    intro slot
    simp only [RegistrationNativeG3Tables.split_join]
  have materialized (physical : PqxdhRecordLiftWorld.State n) :=
    congrArg (fun computation => (fun result => result.1.1) <$> computation)
      (ghost_fixed_client_seed_source configuration bounds first second budget previous ensureInit identityIndex serverKeyId
        (RegistrationNativeG3MetricWorld.handler setup codec route) (RegistrationNativeG3Tables.join materials seeds)
        seeds aligned target physical)
  have framed := fixed_realized_input_value setup codec route seeds (RegistrationNativeG3Tables.join materials seeds)
    (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId true target)
    PqxdhRegistrationJointKemSecondEntry.emptyAlloc (completedAttempts seeds (initialAttempts n)).world
  have cold : view (completedAttempts seeds (initialAttempts n)).world = (initialAttempts n).world := rfl
  rw [cold] at framed
  exact (materialized _).symm.trans (framed.trans (materialized _))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual decorated hidden run and the exact accepted known Ghost marginal have the same source rendering frame and log law. Both original computations are retained; no log is recovered from a projection. -/
theorem ghost_decorated_frame_law {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity) :
    LazyOracleDiscard.LawEq
      (decoratedFrame <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
          (ghostWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId
            (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) target)).run' (initialAttempts n).world)
      (decoratedFrame <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostWork (n := n)
            configuration bounds first second budget previous ensureInit identityIndex serverKeyId target)).run' (initialAttempts n).world) := by
  have completed := (ghostWorkWith_materialized_law (n := n) configuration bounds first second budget previous ensureInit
    identityIndex serverKeyId codec route target).map decoratedFrame
  simp only [map_bind, Functor.map_map, RegistrationNativeG3GuardedMaterializedWorld.source] at completed
  simp only [StateT.run'_eq, Functor.map_map]
  let knownFixed (materials : RegistrationNativeG3Tables.MaterialTable n)
      (seeds : RegistrationNativeG3Tables.SeedTable n) (physical : PqxdhRecordLiftWorld.State n) :=
    (fun result => decoratedFrame result.1.1) <$> fixedWorldRun (RegistrationNativeG3MetricWorld.handler setup codec route)
      (RegistrationNativeG3Tables.join materials seeds)
      (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId false target)
      PqxdhRegistrationJointKemSecondEntry.emptyAlloc physical
  have aligned : LazyOracleDiscard.LawEq
      (do let seeds ← $ᵗ RegistrationNativeG3SeedTableCompletion.Table n
          (fun result => decoratedFrame result.1) <$>
            (simulateQ (CborRecordWorldSimulation.guarded setup codec route ∘ₛ realize seeds)
              (ghostWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId
                (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) target)).run
                  (completedAttempts seeds (initialAttempts n)).world)
      (do let seeds ← $ᵗ RegistrationNativeG3Tables.SeedTable n
          let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable n
          knownFixed materials seeds (completedAttempts seeds (initialAttempts n)).world) := by
    apply LazyOracleDiscard.LawEq.bind (LazyOracleDiscard.LawEq.refl _)
    intro seeds
    simpa only [StateT.run'_eq, Functor.map_map, knownFixed] using
      ghost_realized_aligned_frame_law configuration bounds first second budget previous ensureInit identityIndex serverKeyId
        codec route seeds target (completedAttempts seeds (initialAttempts n)).world
  have erase : (do let seeds ← $ᵗ RegistrationNativeG3Tables.SeedTable n
                   let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable n
                   knownFixed materials seeds (completedAttempts seeds (initialAttempts n)).world) =
      (do let seeds ← $ᵗ RegistrationNativeG3Tables.SeedTable n
          let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable n
          knownFixed materials seeds (initialAttempts n).world) := by
    apply bind_congr
    intro seeds
    apply bind_congr
    intro materials
    have actual := congrArg (fun computation => decoratedFrame <$> computation)
      (ghost_known_completed_input_value configuration bounds first second budget previous ensureInit identityIndex serverKeyId
        codec route materials seeds target)
    simpa only [Functor.map_map, knownFixed] using actual
  have swap := LazyOracleDiscard.lawEq_swap
    ($ᵗ RegistrationNativeG3Tables.SeedTable n) ($ᵗ RegistrationNativeG3Tables.MaterialTable n)
    (fun seeds materials => knownFixed materials seeds (initialAttempts n).world)
  have known := (ghost_point_fixed_value_split (n := n) configuration bounds first second budget previous ensureInit
    identityIndex serverKeyId codec route false target (initialAttempts n).world).map decoratedFrame
  have endpoint : LazyOracleDiscard.LawEq
      (do let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable n
          let seeds ← $ᵗ RegistrationNativeG3Tables.SeedTable n
          knownFixed materials seeds (initialAttempts n).world)
      ((fun result => decoratedFrame result.1) <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostWork (n := n)
            configuration bounds first second budget previous ensureInit identityIndex serverKeyId target)).run (initialAttempts n).world) := by
    simpa only [map_bind, Functor.map_map, ghostWorkWith_known, StateT.run'_eq, knownFixed] using known.symm
  exact completed.symm.trans (aligned.trans ((LazyOracleDiscard.LawEq.of_eq erase).trans (swap.trans endpoint)))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The required actual public-value/ledger/log/inFlight decorated projection has the same known and hidden law. The exact accepted Ghost marginal remains the known side. -/
theorem ghost_decorated_public_law {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity) :
    LazyOracleDiscard.LawEq
      (decoratedPublic <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
          (ghostWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId
            (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) target)).run' (initialAttempts n).world)
      (decoratedPublic <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostWork (n := n)
            configuration bounds first second budget previous ensureInit identityIndex serverKeyId target)).run' (initialAttempts n).world) := by
  have actual := (ghost_decorated_frame_law (n := n) configuration bounds first second budget previous ensureInit
    identityIndex serverKeyId codec route target).map decoratedPublic
  simpa only [Functor.map_map, decorated_frame_public] using actual

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The stronger internal rendering-frame/log equality also gives ordinary equality in distribution, with no global assumption on the source-state carrier. -/
theorem ghost_decorated_frame_eq {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity) :
    (decoratedFrame <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (ghostWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) target)).run' (initialAttempts n).world) =ᵈ
    (decoratedFrame <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostWork (n := n)
          configuration bounds first second budget previous ensureInit identityIndex serverKeyId target)).run' (initialAttempts n).world) := by
  let : MeasurableSpace (RegistrationNativeEntropyRun.Outcome (EA n source KemSK P × Log n) (Value × Out)) := ⊤
  exact EvalDistEq.of_evalDist_eq
    (ghost_decorated_frame_law (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId
      codec route target).evalDist_eq

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The required public decorated equality holds in the original probability semantics, retaining all original supported outcomes. -/
theorem ghost_decorated_public_eq {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity) :
    (decoratedPublic <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (ghostWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) target)).run' (initialAttempts n).world) =ᵈ
    (decoratedPublic <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostWork (n := n)
          configuration bounds first second budget previous ensureInit identityIndex serverKeyId target)).run' (initialAttempts n).world) := by
  have actual := (ghost_decorated_frame_eq (n := n) configuration bounds first second budget previous ensureInit
    identityIndex serverKeyId codec route target).map decoratedPublic
  simpa only [Functor.map_map, decorated_frame_public] using actual

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual hidden supported source result has an actual known supported result with the same rendering frame and log. This is only forward support transport from exact marginals, never a recovered-log probability coupling. -/
theorem ghost_hidden_frame_supported {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity)
    (result : RegistrationNativeEntropyRun.Outcome (EA n source KemSK P × Log n) (Value × Out))
    (reached : result ∈ support
      ((simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (ghostWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) target)).run' (initialAttempts n).world)) :
    ∃ known ∈ support
      ((simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostWork (n := n)
          configuration bounds first second budget previous ensureInit identityIndex serverKeyId target)).run' (initialAttempts n).world),
      decoratedFrame known = decoratedFrame result := by
  have mapped : decoratedFrame result ∈ support
      (decoratedFrame <$> (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (ghostWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) target)).run' (initialAttempts n).world) := by
    rw [support_map]
    exact ⟨result, reached, rfl⟩
  rw [OracleComp.support_eq_of_evalDistEq (ghost_decorated_frame_eq (n := n) configuration bounds first second budget previous
    ensureInit identityIndex serverKeyId codec route target), support_map] at mapped
  exact mapped

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Exact known/hidden decorated equality retains the public result and the computed Ghost-slot map. Actual hidden-slot presence for LR/APP remains a separate internal obligation. -/
theorem ghost_decorated_slots_eq {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity) :
    (ghostSlotPublic <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (ghostWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) target)).run' (initialAttempts n).world) =ᵈ
    (ghostSlotPublic <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostWork (n := n)
          configuration bounds first second budget previous ensureInit identityIndex serverKeyId target)).run' (initialAttempts n).world) := by
  have actual := (ghost_decorated_frame_eq (n := n) configuration bounds first second budget previous ensureInit
    identityIndex serverKeyId codec route target).map ghostSlotPublic
  simpa only [Functor.map_map, ghost_slot_public_frame] using actual

end Client
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.realized_world_input_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.realized_world_input_value

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.realized_world_input_value includes [BeaconcryptCore.Computational.RegistrationNativeG3GuardedMaterializedWorldProgram.program_project]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.metric_realized_input_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.metric_realized_input_value

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.metric_realized_input_value includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.realized_world_input_value]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_realized_input_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_realized_input_value

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_realized_input_value includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.metric_realized_input_value]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostSlotPublic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostSlotPublic

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostSlotPublic includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostSlots]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_slot_public_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_slot_public_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_slot_public_frame excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_known_completed_input_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_known_completed_input_value

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_known_completed_input_value includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_client_seed_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_frame_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_frame_law

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_frame_law includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_materialized_law]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_public_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_public_law

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_public_law includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_frame_law]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_frame_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_frame_eq

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_frame_eq includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_frame_law]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_public_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_public_eq

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_public_eq includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_frame_eq]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_hidden_frame_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_hidden_frame_supported

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_hidden_frame_supported includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_frame_eq]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_slots_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_slots_eq

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_slots_eq includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_decorated_frame_eq]
