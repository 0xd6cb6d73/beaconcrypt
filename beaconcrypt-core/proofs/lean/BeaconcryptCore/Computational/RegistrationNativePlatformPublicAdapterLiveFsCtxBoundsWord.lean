-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsLowWord
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentWordDispatch

/-! The original four-way Word service supplies its concrete resource facts internally. Public view, arbitrary-transcript disclosure and the real stateful KEM provider remain unrestricted zero-CTX-class operations; only low commands consume the original Fin12 allowances. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec VQuery)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I E A : Type} {base : OracleSpec I}
variable {budget : PqxdhDeploymentInterface.Budget}

/-- Only actual low commands have an active original Fin12 core class. -/
def wordClass : VQuery → Option (Fin 12)
  | .low _ query => some (RegistrationNativeLedgerCaps.coreKind
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query))
  | _ => none

variable [BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]

/-- All four literal Word branches retain their exact configured callbacks, arguments and reached states under internally proved allowances. -/
theorem word_query_class (kind : QueryClass)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (query : VQuery) (before : State n source P KemSK) :
    ((Component.wordQueries cfg rootIndex target query).run before).IsQueryBoundP
      (servicePredicate kind) ((wordClass query).elim 0 (coreCost kind)) := by
  cases query with
  | view => exact cell_work_class kind _ before
  | low parsed query => exact low_query_class kind cfg rootIndex parsed query before
  | read transcript request => exact cell_work_class kind _ before
  | kem handle => exact read_kem_class kind cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle before

/-- Every possible Word query retains the original disclosure/provider/size gates, and every actual entered selected plaintext fits internally. -/
theorem word_query_fits
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (query : VQuery) (before : State n source P KemSK) :
    ((Component.wordQueries cfg rootIndex target query).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ Usize.max) := by
  cases query with
  | low parsed query => exact low_query_fits cfg rootIndex parsed query before
  | view => exact no_seals_plaintext_fits _ _ (word_query_class .seal cfg rootIndex target .view before)
  | read transcript request =>
    exact no_seals_plaintext_fits _ _ (word_query_class .seal cfg rootIndex target (.read transcript request) before)
  | kem handle => exact no_seals_plaintext_fits _ _ (word_query_class .seal cfg rootIndex target (.kem handle) before)

/-- Class caps on a local arbitrary adaptive Word program yield its exact weighted sum; no cap is imposed on inactive view/read/provider requests. -/
theorem word_program_class (kind : QueryClass)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (caps : Fin 12 → Nat)
    (bounded : ∀ index, work.IsQueryBoundP (fun query => wordClass query = some index) (caps index))
    (before : State n source P KemSK) :
    ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before).IsQueryBoundP
      (servicePredicate kind) (∑ index, coreCost kind index * caps index) :=
  partial_weighted_bound wordClass (coreCost kind) caps (Component.wordQueries cfg rootIndex target)
    (servicePredicate kind) work bounded
    (fun query current => word_query_class kind cfg rootIndex target query current) before

/-- Adaptive Word continuations retain the internally discharged plaintext cap across every actual reached state. -/
theorem word_program_fits
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK) :
    ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ Usize.max) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
    rw [simulateQ_query_bind, StateT.run_bind]
    apply allQueriesSatisfy_bind (word_query_fits cfg rootIndex target query before)
    intro actual
    exact ih actual.1 actual.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.wordClass' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.wordClass

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_query_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_query_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_query_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_query_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_program_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_program_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_program_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_program_fits

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.wordClass includes [
  BeaconcryptCore.Computational.RegistrationNativeLedgerCaps.coreKind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_query_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.low_query_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cell_work_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.read_kem_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_query_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_query_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.low_query_fits]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_program_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.partial_weighted_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_query_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_program_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_query_fits]
