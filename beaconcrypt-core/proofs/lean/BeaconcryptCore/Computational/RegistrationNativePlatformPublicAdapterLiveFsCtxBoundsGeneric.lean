-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsSource

/-! Generic source low-command caps pass through the same actual initialized Word and CTX compilation. Per-query callback costs and entered-plaintext sizes are proved internally; these hypotheses count only the upper program's own low queries. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
private theorem mapped_fits {ι X Y : Type} {spec : OracleSpec ι}
    (work : OracleComp spec X) (f : X → Y) (predicate : spec.Domain → Prop) [DecidablePred predicate]
    (fits : work.AllQueriesSatisfy predicate) : (f <$> work).AllQueriesSatisfy predicate := by
  exact (isQueryBoundP_zero_iff _ predicate).mp ((isQueryBoundP_map_iff work f 0).mpr
    ((isQueryBoundP_zero_iff work predicate).mpr fits))

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I E R A J U : Type}
variable {base : OracleSpec I} {upperSpec : OracleSpec J} {budget : PqxdhDeploymentInterface.Budget}
variable [BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable [BeaconcryptCore.Refinement.PublicWrapperPlatform.Material]
variable [BeaconcryptCore.Refinement.PublicWrapperPlatform.Platform]
variable [BeaconcryptCore.Refinement.AdapterInitEdPrimitive.Operations]

/-- The generic upper's own low-query caps suffice at every actual initialized Word state. Views, reads and provider calls require no extra class budget. -/
theorem upper_ready_class (kind : QueryClass)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (upper : QueryImpl upperSpec (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (work : OracleComp upperSpec A) (upperBefore : U) (cap : Fin 12 → Nat)
    (bounded : ∀ index, ((simulateQ upper work).run upperBefore).IsQueryBoundP
      (fun query => wordClass query = some index) (cap index))
    (previous : P) (ready : BeaconcryptCore.Refinement.AdapterServerConstructorInitialized.Ready n KemSK R source) :
    (Component.InitializedWord.clientWork cfg rootIndex target upper work upperBefore previous ready).IsQueryBoundP
      (servicePredicate kind) (∑ index, coreCost kind index * cap index) := by
  rw [Component.InitializedWord.client_work_run, isQueryBoundP_map_iff]
  exact word_program_class kind (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial)
    rootIndex target _ cap bounded _

/-- Every generic upper client retains the actual entered-plaintext representation cap, independently of any source query count. -/
theorem upper_ready_fits
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (upper : QueryImpl upperSpec (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (work : OracleComp upperSpec A) (upperBefore : U)
    (previous : P) (ready : BeaconcryptCore.Refinement.AdapterServerConstructorInitialized.Ready n KemSK R source) :
    (Component.InitializedWord.clientWork cfg rootIndex target upper work upperBefore previous ready).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ Usize.max) := by
  rw [Component.InitializedWord.client_work_run]
  apply mapped_fits
  exact word_program_fits (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial)
    rootIndex target _ _

/-- The full same-Ready generic CTX call preserves each internally derived class bill through the cell evaluator, compiler and final output projection. -/
theorem ctx_ready_class (kind : QueryClass)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (depth : Nat)
    (upper : QueryImpl upperSpec (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (work : OracleComp upperSpec A) (upperBefore : U) (cap : Fin 12 → Nat)
    (bounded : ∀ index, ((simulateQ upper work).run upperBefore).IsQueryBoundP
      (fun query => wordClass query = some index) (cap index))
    (previous : P) (ready : BeaconcryptCore.Refinement.AdapterServerConstructorInitialized.Ready n KemSK R source) :
    (Component.ClientRun.ctxRun cfg rootIndex target world stop direction depth upper work upperBefore previous ready).IsQueryBoundP
      (classPredicate kind) (∑ index, coreCost kind index * cap index) := by
  unfold Component.ClientRun.ctxRun Component.ClientRun.ctxRunFull
  rw [isQueryBoundP_map_iff]
  exact compiler_class_bound kind _ _
    (evaluate_class_bound kind cfg.setup.source world stop direction depth _ _
      (upper_ready_class kind cfg rootIndex target upper work upperBefore cap bounded previous ready)) 0

/-- The generic output projection erases no entered plaintext and introduces no caller size promise. -/
theorem ctx_ready_fits
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (depth : Nat)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (upper : QueryImpl upperSpec (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (work : OracleComp upperSpec A) (upperBefore : U)
    (previous : P) (ready : BeaconcryptCore.Refinement.AdapterServerConstructorInitialized.Ready n KemSK R source) :
    (Component.ClientRun.ctxRun cfg rootIndex target world stop direction depth upper work upperBefore previous ready).AllQueriesSatisfy
      (PlaintextFits (RegistrationNativePlaintextPredicates.payloadCap bounds)) := by
  unfold Component.ClientRun.ctxRun Component.ClientRun.ctxRunFull
  apply mapped_fits
  apply compiler_plaintext_fits
  apply evaluate_plaintext_fits
  exact (upper_ready_fits cfg rootIndex target upper work upperBefore previous ready).mono
    (fun query fits => Nat.le_trans fits (Nat.le_max_left _ _))

/-- All four same-Ready generic bills use only source low-query caps, with the original per-command allowance table and cumulative plaintext bytes. -/
theorem ctx_ready_bounds
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (depth : Nat)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (upper : QueryImpl upperSpec (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (work : OracleComp upperSpec A) (upperBefore : U) (cap : Fin 12 → Nat)
    (bounded : ∀ index, ((simulateQ upper work).run upperBefore).IsQueryBoundP
      (fun query => wordClass query = some index) (cap index))
    (previous : P) (ready : BeaconcryptCore.Refinement.AdapterServerConstructorInitialized.Ready n KemSK R source) :
    let result := Component.ClientRun.ctxRun cfg rootIndex target world stop direction depth upper work upperBefore previous ready
    result.IsQueryBoundP HashRoute (∑ index, coreCost .hash index * cap index) ∧
      result.IsQueryBoundP (TargetClass SourceSeal) (∑ index, coreCost .seal index * cap index) ∧
      result.IsQueryBoundP (TargetClass IsRawQuery) (∑ index, coreCost .raw index * cap index) ∧
      PlaintextBound result ((∑ index, coreCost .seal index * cap index) * RegistrationNativePlaintextPredicates.payloadCap bounds) := by
  dsimp only
  refine ⟨ctx_ready_class .hash cfg rootIndex target world stop direction depth upper work upperBefore cap bounded previous ready,
    ctx_ready_class .seal cfg rootIndex target world stop direction depth upper work upperBefore cap bounded previous ready,
    ctx_ready_class .raw cfg rootIndex target world stop direction depth upper work upperBefore cap bounded previous ready, ?_⟩
  exact plaintext_of_seals _ _ _
    (ctx_ready_class .seal cfg rootIndex target world stop direction depth upper work upperBefore cap bounded previous ready)
    (ctx_ready_fits cfg rootIndex target world stop direction depth bounds upper work upperBefore previous ready)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.upper_ready_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.upper_ready_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.upper_ready_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.upper_ready_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ctx_ready_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ctx_ready_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ctx_ready_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ctx_ready_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ctx_ready_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ctx_ready_bounds

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.upper_ready_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_program_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.upper_ready_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_program_fits]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ctx_ready_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiler_class_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.evaluate_class_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.upper_ready_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ctx_ready_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiler_plaintext_fits,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.evaluate_plaintext_fits,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.upper_ready_fits]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ctx_ready_bounds includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ctx_ready_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ctx_ready_fits,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.plaintext_of_seals]
