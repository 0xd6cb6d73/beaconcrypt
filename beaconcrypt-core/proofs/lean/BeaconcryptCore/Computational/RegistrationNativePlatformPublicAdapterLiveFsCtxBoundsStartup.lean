-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsGeneric

/-! Literal startup samples keep their full outcomes and make only original ambient-coin queries. The same packet, OWN Ready, preparation and World continuation retain the internally proved CTX class and plaintext bounds. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsCtxRoute

/-- Original ambient draws have zero cost in these three CTX classes, while retaining every actual sampled value. -/
theorem sampling_class {A : Type} (kind : QueryClass) (work : ProbComp A) :
    (Sampling.sample work).IsQueryBoundP (classPredicate kind) 0 := by
  unfold Sampling.sample
  induction work using OracleComp.inductionOn with
  | pure value =>
    rw [simulateQ_pure]
    exact isQueryBoundP_pure _ _ _
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    have head : (Sampling.coin query).IsQueryBoundP (classPredicate kind) 0 := by
      cases kind <;> simp [Sampling.coin, classPredicate, HashRoute, TargetClass, SourceHash, SourceSeal, IsRawQuery]
    simpa only [Nat.zero_add] using isQueryBoundP_bind head (fun value _ => ih value)

/-- Ambient startup draws never submit a selected plaintext, without bounding their number of original uniform queries. -/
theorem sampling_fits {A : Type} (work : ProbComp A) (maximum : Nat) :
    (Sampling.sample work).AllQueriesSatisfy (PlaintextFits maximum) := by
  have zero := sampling_class .seal work
  have clear : (Sampling.sample work).AllQueriesSatisfy (fun query => ¬ TargetClass SourceSeal query) := by
    apply (isQueryBoundP_zero_iff _ _).mp
    simpa only [classPredicate, not_not] using zero
  exact clear.mono (fun query absent entered => False.elim (absent entered))

private theorem sample_then_class {A B : Type} (kind : QueryClass) (work : ProbComp A)
    (next : A → OracleComp AdaptiveCtxDynamicKnownKeys.Spec B) (amount : Nat)
    (bounded : ∀ value, (next value).IsQueryBoundP (classPredicate kind) amount) :
    (Sampling.sample work >>= next).IsQueryBoundP (classPredicate kind) amount := by
  simpa only [Nat.zero_add] using isQueryBoundP_bind (sampling_class kind work) (fun value _ => bounded value)

private theorem mapped_fits_start {A B : Type} (work : OracleComp AdaptiveCtxDynamicKnownKeys.Spec A)
    (f : A → B) (maximum : Nat) (fits : work.AllQueriesSatisfy (PlaintextFits maximum)) :
    (f <$> work).AllQueriesSatisfy (PlaintextFits maximum) := by
  exact (isQueryBoundP_zero_iff _ _).mp ((isQueryBoundP_map_iff work f 0).mpr
    ((isQueryBoundP_zero_iff work _).mpr fits))

open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error A J U : Type}
variable {base : OracleSpec I} {upperSpec : OracleSpec J}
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
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (rootIndex : Nat) (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
variable (upper : RegistrationNativeExperiment.Public → QueryImpl upperSpec
  (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
variable (work : RegistrationNativeExperiment.Public → OracleComp upperSpec A)
variable (upperBefore : RegistrationNativeExperiment.Public → U)
variable (direction : Direction) (depth : Nat)

/-- The actual same-Ready continuation derives its class bill from source low caps, before any startup averaging. -/
theorem slot_ready_class (kind : QueryClass) (cap : Fin 12 → Nat)
    (bounded : ∀ publication index, ((simulateQ (upper publication) (work publication)).run (upperBefore publication)).IsQueryBoundP
      (fun query => wordClass query = some index) (cap index))
    (world : CellService.World) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    (slotReadyRun configuration target rootIndex previous upper work upperBefore direction depth world ready prepared).IsQueryBoundP
      (classPredicate kind) (∑ index, coreCost kind index * cap index) := by
  unfold slotReadyRun
  rw [isQueryBoundP_map_iff]
  exact ctx_ready_class kind _ rootIndex target world _ direction depth
    (upper ready.initial.public) (work ready.initial.public) (upperBefore ready.initial.public)
    cap (bounded ready.initial.public) previous ready

/-- Every possible actual Ready/Prepared continuation has the same unconditional plaintext fit. -/
theorem slot_ready_fits (bounds : PqxdhDeploymentInterface.FreshBounds)
    (world : CellService.World) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    (slotReadyRun configuration target rootIndex previous upper work upperBefore direction depth world ready prepared).AllQueriesSatisfy
      (PlaintextFits (RegistrationNativePlaintextPredicates.payloadCap bounds)) := by
  unfold slotReadyRun
  apply mapped_fits_start
  exact ctx_ready_fits _ rootIndex target world _ direction depth bounds
    (upper ready.initial.public) (work ready.initial.public) (upperBefore ready.initial.public) previous ready

variable [AdapterServerConstructorPrimitive.Standard]

/-- Literal startup, OWN Ready, one preparation and World sampling add no CTX-class cost and keep every original failure branch. -/
theorem startup_class (kind : QueryClass) (cap : Fin 12 → Nat)
    (bounded : ∀ publication index, ((simulateQ (upper publication) (work publication)).run (upperBefore publication)).IsQueryBoundP
      (fun query => wordClass query = some index) (cap index)) :
    (ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore direction depth).IsQueryBoundP
      (classPredicate kind) (∑ index, coreCost kind index * cap index) := by
  unfold ctxRunOf
  apply sample_then_class
  intro actual
  split
  · exact isQueryBoundP_pure _ _ _
  · apply sample_then_class
    intro prepared
    apply sample_then_class
    intro world
    exact slot_ready_class configuration target rootIndex previous upper work upperBefore direction depth kind cap bounded world _ prepared

/-- Startup failure and every successful sampled branch preserve the actual entered-plaintext fit without any caller condition. -/
theorem startup_fits (bounds : PqxdhDeploymentInterface.FreshBounds) :
    (ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore direction depth).AllQueriesSatisfy
      (PlaintextFits (RegistrationNativePlaintextPredicates.payloadCap bounds)) := by
  unfold ctxRunOf
  apply allQueriesSatisfy_bind (sampling_fits _ _)
  intro actual
  split
  · exact allQueriesSatisfy_pure _ _
  · apply allQueriesSatisfy_bind (sampling_fits _ _)
    intro prepared
    apply allQueriesSatisfy_bind (sampling_fits _ _)
    intro world
    exact slot_ready_fits configuration target rootIndex previous upper work upperBefore direction depth bounds world _ prepared

/-- Every upper client with the prescribed source low-class and read caps has these four literal startup CTX bills, for both directions and every depth including zero. Reads have the internally proved per-read CTX cost zero. -/
theorem run_bounds_of (bounds : PqxdhDeploymentInterface.FreshBounds) (cap : Fin 12 → Nat) (qRead : Nat)
    (bounded : ∀ publication index, ((simulateQ (upper publication) (work publication)).run (upperBefore publication)).IsQueryBoundP
      (fun query => wordClass query = some index) (cap index))
    (_reads : ∀ publication, ((simulateQ (upper publication) (work publication)).run (upperBefore publication)).IsQueryBoundP
      (fun query => match query with | .read _ _ => True | _ => False) qRead) :
    let result := ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore direction depth
    result.IsQueryBoundP HashRoute ((∑ index, coreCost .hash index * cap index) + qRead * 0) ∧
      result.IsQueryBoundP (TargetClass SourceSeal) ((∑ index, coreCost .seal index * cap index) + qRead * 0) ∧
      result.IsQueryBoundP (TargetClass IsRawQuery) ((∑ index, coreCost .raw index * cap index) + qRead * 0) ∧
      PlaintextBound result (((∑ index, coreCost .seal index * cap index) + qRead * 0) * RegistrationNativePlaintextPredicates.payloadCap bounds) := by
  dsimp only
  simp only [Nat.mul_zero, Nat.add_zero]
  refine ⟨startup_class configuration target rootIndex identityIndex identifier rng previous upper work upperBefore direction depth .hash cap bounded,
    startup_class configuration target rootIndex identityIndex identifier rng previous upper work upperBefore direction depth .seal cap bounded,
    startup_class configuration target rootIndex identityIndex identifier rng previous upper work upperBefore direction depth .raw cap bounded, ?_⟩
  exact plaintext_of_seals _ _ _
    (startup_class configuration target rootIndex identityIndex identifier rng previous upper work upperBefore direction depth .seal cap bounded)
    (startup_fits configuration target rootIndex identityIndex identifier rng previous upper work upperBefore direction depth bounds)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sampling_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sampling_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sampling_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sampling_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.slot_ready_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.slot_ready_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.slot_ready_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.slot_ready_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.startup_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.startup_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.startup_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.startup_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.run_bounds_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.run_bounds_of

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sampling_class includes [
  OracleComp.isQueryBoundP_bind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sampling_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sampling_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.slot_ready_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ctx_ready_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.slot_ready_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ctx_ready_fits]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.startup_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sampling_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.slot_ready_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.startup_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sampling_fits,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.slot_ready_fits]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.run_bounds_of includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.startup_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.startup_fits,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.plaintext_of_seals]
