-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkTypedWord

/-! Public work coordinates compose the original secrecy-ledger class counts with actual native command costs. All per-query statements retain arbitrary entering ledger state; no client is reinitialized. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- Class of the exact original public or refused low command. -/
def lowKind (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) : Fin 12 :=
  RegistrationNativeLedgerCaps.coreKind (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query)

/-- Public finite formula: original ledger coin/send allowances times explicit native costs. -/
def classCost (bounds : PqxdhDeploymentInterface.FreshBounds) (_budget : PqxdhDeploymentInterface.Budget)
    (_qGenerate qSign qKeygen qEncap : Nat) (caps : RegistrationNativePlatformPublicExternalCaps.Caps) : Fin 14 → Nat :=
  fun kind => ∑ core : Fin 12, coreCost qSign qKeygen qEncap caps core *
    PqxdhDeploymentCompileSecrecy.wrapCost bounds core kind

/-- Public work cap for the original fourteen query classes and live reads. -/
def qWork (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
    (qRead qGenerate qSign qKeygen qEncap : Nat) (caps : RegistrationNativePlatformPublicExternalCaps.Caps) : Nat :=
  (∑ kind : Fin 14, budget.cap kind * classCost bounds budget qGenerate qSign qKeygen qEncap caps kind) + qRead * readCost

/-- Total weighted transfer retains the complete reply/state, counting every target index. -/
theorem weighted_total {Kind ι κ A State : Type} [Fintype Kind] [DecidableEq Kind]
    {spec : OracleSpec ι} {target : OracleSpec κ}
    (classify : spec.Domain → Kind) (cost budget : Kind → Nat)
    (impl : QueryImpl spec (StateT State (OracleComp target))) (work : OracleComp spec A)
    (bounded : ∀ kind, work.IsQueryBoundP (fun query => classify query = kind) (budget kind))
    (step : ∀ query before, ((impl query).run before).IsTotalQueryBound (cost (classify query)))
    (before : State) :
    ((simulateQ impl work).run before).IsTotalQueryBound (∑ kind, cost kind * budget kind) := by
  simpa only [IsQueryBoundP, IsTotalQueryBound, not_true_eq_false, false_or, ↓reduceIte] using
    FinitePartitionQueryBounds.weighted_bound classify cost budget impl (fun _ => True) work bounded
      (fun query state => by
        simpa only [IsQueryBoundP, IsTotalQueryBound, not_true_eq_false, false_or, ↓reduceIte] using step query state) before

/-- Original lowering may refuse, and every emitted public/refused command keeps its native class. -/
theorem ledger_lower_class (query : RegistrationNativeInterface.Spec.Domain) (kind : Fin 12) :
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower query).IsQueryBoundP
      (fun request => lowKind request = kind)
      (if RegistrationNativeLedgerCaps.coreKind query = kind then 1 else 0) := by
  cases query with
  | inl coin =>
    dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
    erw [isQueryBoundP_query_iff]
    intro counted
    simp only [lowKind, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore] at counted
    simp only [counted, ite_true]
    decide
  | inr command =>
    cases command <;> dsimp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
    all_goals try split_ifs
    all_goals try split
    all_goals try split_ifs
    all_goals try (rename_i gate; first | erw [dite_eq_left gate] | erw [dite_eq_right gate])
    all_goals first
      | trivial
      | (erw [isQueryBoundP_query_iff]
         intro counted
         simp_all [lowKind, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
           RegistrationNativePlatformPublicAdapterInterface.nativeCore, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
           RegistrationNativeLedgerCaps.coreKind, RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand,
           PqxdhDeploymentCompileBudget.commandKind])

private theorem native_ledger_classes {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (query : RegistrationNativeInterface.FullSpec.Domain)
    (before : RegistrationNativeLedger.State) (kind : Fin 12) :
    (simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
      ((RegistrationNativeLedger.handler crypto codec serverKid bounds query).run before)).IsQueryBoundP
      (fun request => lowKind request = kind)
      (PqxdhDeploymentCompileSecrecy.wrapCost bounds kind (RegistrationNativeInterface.queryClass query)) := by
  exact RawCtxSourceOpen.simulate_bound RegistrationNativePlatformPublicAdapterLedgerCompile.lower
    (fun request => RegistrationNativeLedgerCaps.coreKind request = kind) (fun request => lowKind request = kind)
    _ _ (RegistrationNativeLedgerCaps.step_bound crypto codec serverKid bounds kind query before)
    (fun request => ledger_lower_class request kind)

/-- The actual mode-P ledger has the original class allowances at every complete saved ledger. -/
theorem original_ledger_classes {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (before : RegistrationNativeLedger.State) (kind : Fin 12) :
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds .P query).run before).IsQueryBoundP
      (fun request => lowKind request = kind)
      (PqxdhDeploymentCompileSecrecy.wrapCost bounds kind
        (RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query))) := by
  have transfer := native_ledger_classes crypto codec serverKid bounds
    (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) before kind
  cases query with
  | inl core =>
    cases core with
    | inl coin =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper, QueryImpl.compose,
        RegistrationNativePlatformPublicAdapterInterface.modeAdapter, RegistrationNativePlatformPublicAdapterInterface.nativeQuery,
        RegistrationNativePlatformPublicAdapterInterface.nativeCore]
      erw [simulateQ_spec_query]
      exact transfer
    | inr command =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper, QueryImpl.compose,
        RegistrationNativePlatformPublicAdapterInterface.modeAdapter, RegistrationNativePlatformPublicAdapterInterface.nativeQuery,
        RegistrationNativePlatformPublicAdapterInterface.nativeCore]
      erw [simulateQ_spec_query]
      simp only [RegistrationNativeInterface.observeFull, bind_pure_comp]
      erw [simulateQ_map, StateT.run_map, isQueryBoundP_map_iff]
      erw [simulateQ_spec_query]
      exact transfer
  | inr secrecy =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterInterface.modeAdapter, RegistrationNativePlatformPublicAdapterInterface.nativeQuery]
    erw [simulateQ_spec_query]
    exact transfer

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.lowKind' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.lowKind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.classCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.classCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.qWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.qWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.weighted_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.weighted_total

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.ledger_lower_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.ledger_lower_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.original_ledger_classes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.original_ledger_classes

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.lowKind includes [
  BeaconcryptCore.Computational.RegistrationNativeLedgerCaps.coreKind,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.classCost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.coreCost,
  BeaconcryptCore.Computational.PqxdhDeploymentCompileSecrecy.wrapCost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.qWork includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.classCost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.readCost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.weighted_total includes [
  BeaconcryptCore.Computational.FinitePartitionQueryBounds.weighted_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.ledger_lower_class includes [
  OracleComp.isQueryBoundP_query_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.original_ledger_classes includes [
  BeaconcryptCore.Computational.RegistrationNativeLedgerCaps.step_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.ledger_lower_class]
