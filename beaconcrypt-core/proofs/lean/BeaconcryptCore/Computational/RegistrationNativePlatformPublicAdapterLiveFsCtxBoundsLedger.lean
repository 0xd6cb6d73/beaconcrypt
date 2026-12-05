-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsWord
import BeaconcryptCore.Computational.RegistrationNativeLedgerRecordBounds

/-! Original aggregate send/raw bounds join the two roles before resource transfer. This retains the complete actual ledger/reply/backend state and counts each Test/Fresh request's one chosen send, without adding independent marginal send caps. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {S Reader Response : Type}

/-- Ordinary requests retain their core cost; Test/Fresh enter at most one send and no raw opening. -/
def ledgerCost (kind : QueryClass) : RegistrationNativeInterface.FullSpec.Domain → Nat
  | .inl query => coreCost kind (RegistrationNativeLedgerCaps.coreKind query)
  | .inr _ => match kind with | .raw => 0 | _ => 1

private def nativeLedgerClass (query : RegistrationNativeInterface.Spec.Domain) : Fin 10 :=
  let index := RegistrationNativeLedgerCaps.coreKind query
  if smaller : index.val < 8 then ⟨index.val, Nat.lt_trans smaller (by decide)⟩
  else if index.val = 8 ∨ index.val = 10 then 8 else 9

private def nativeLedgerCost (kind : QueryClass) (index : Fin 10) : Nat :=
  coreCost kind ⟨index.val, Nat.lt_trans index.isLt (by decide)⟩

private def nativeLedgerCaps (bounds : PqxdhDeploymentInterface.FreshBounds) (full : Fin 14) (index : Fin 10) : Nat :=
  if index.val = 8 then PqxdhRecordLiftBudget.recordCost .send full
  else if index.val = 9 then PqxdhRecordLiftBudget.recordCost .raw full
  else PqxdhDeploymentCompileSecrecy.wrapCost bounds ⟨index.val, Nat.lt_trans index.isLt (by decide)⟩ full

private theorem native_ledger_cost_eq (kind : QueryClass) (query : RegistrationNativeInterface.Spec.Domain) :
    coreCost kind (RegistrationNativeLedgerCaps.coreKind query) = nativeLedgerCost kind (nativeLedgerClass query) := by
  cases query with
  | inl coin => rfl
  | inr command => cases command <;> cases kind <;> rfl

private theorem native_ledger_caps
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativeInterface.FullSpec.Domain) (ledger : RegistrationNativeLedger.State) (index : Fin 10) :
    ((RegistrationNativeLedger.handler crypto codec serverKid bounds query).run ledger).IsQueryBoundP
      (fun request => nativeLedgerClass request = index)
      (nativeLedgerCaps bounds (RegistrationNativeInterface.queryClass query) index) := by
  fin_cases index
  · apply IsQueryBoundP.of_imp ?_ (RegistrationNativeLedgerCaps.step_bound crypto codec serverKid bounds (0 : Fin 12) query ledger)
    intro request selected
    cases request with
    | inl coin => rfl
    | inr command => cases command <;> cases selected
  · apply IsQueryBoundP.of_imp ?_ (RegistrationNativeLedgerCaps.step_bound crypto codec serverKid bounds (1 : Fin 12) query ledger)
    intro request selected
    cases request with
    | inl coin => cases selected
    | inr command => cases command <;> first | rfl | cases selected
  · apply IsQueryBoundP.of_imp ?_ (RegistrationNativeLedgerCaps.step_bound crypto codec serverKid bounds (2 : Fin 12) query ledger)
    intro request selected
    cases request with
    | inl coin => cases selected
    | inr command => cases command <;> first | rfl | cases selected
  · apply IsQueryBoundP.of_imp ?_ (RegistrationNativeLedgerCaps.step_bound crypto codec serverKid bounds (3 : Fin 12) query ledger)
    intro request selected
    cases request with
    | inl coin => cases selected
    | inr command => cases command <;> first | rfl | cases selected
  · apply IsQueryBoundP.of_imp ?_ (RegistrationNativeLedgerCaps.step_bound crypto codec serverKid bounds (4 : Fin 12) query ledger)
    intro request selected
    cases request with
    | inl coin => cases selected
    | inr command => cases command <;> first | rfl | cases selected
  · apply IsQueryBoundP.of_imp ?_ (RegistrationNativeLedgerCaps.step_bound crypto codec serverKid bounds (5 : Fin 12) query ledger)
    intro request selected
    cases request with
    | inl coin => cases selected
    | inr command => cases command <;> first | rfl | cases selected
  · apply IsQueryBoundP.of_imp ?_ (RegistrationNativeLedgerCaps.step_bound crypto codec serverKid bounds (6 : Fin 12) query ledger)
    intro request selected
    cases request with
    | inl coin => cases selected
    | inr command => cases command <;> first | rfl | cases selected
  · apply IsQueryBoundP.of_imp ?_ (RegistrationNativeLedgerCaps.step_bound crypto codec serverKid bounds (7 : Fin 12) query ledger)
    intro request selected
    cases request with
    | inl coin => cases selected
    | inr command => cases command <;> first | rfl | cases selected
  · apply IsQueryBoundP.of_imp ?_ (RegistrationNativeLedgerRecordBounds.step_bound crypto codec serverKid bounds .send query ledger)
    intro request selected
    cases request with
    | inl coin => cases selected
    | inr command => cases command <;> first | exact Or.inl rfl | exact Or.inr rfl | cases selected
  · apply IsQueryBoundP.of_imp ?_ (RegistrationNativeLedgerRecordBounds.step_bound crypto codec serverKid bounds .raw query ledger)
    intro request selected
    cases request with
    | inl coin => cases selected
    | inr command => cases command <;> first | exact Or.inl rfl | exact Or.inr rfl | cases selected
private theorem core_cost_at (kind : QueryClass) (index : Fin 12) :
    coreCost kind index = ![0, 0,
      (match kind with | .hash => 1 | _ => 0),
      (match kind with | .hash => 1 | _ => 0),
      (match kind with | .hash => 3 | .seal => 1 | .raw => 0),
      (match kind with | .hash => 4 | .seal => 0 | .raw => 1), 0,
      (match kind with | .hash => 1 | _ => 0),
      (match kind with | .raw => 0 | _ => 1), openingCost kind,
      (match kind with | .raw => 0 | _ => 1), openingCost kind] index := by
  fin_cases index <;> rfl

private theorem native_ledger_sum (kind : QueryClass) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativeInterface.FullSpec.Domain) :
    (∑ index : Fin 10, nativeLedgerCost kind index * nativeLedgerCaps bounds (RegistrationNativeInterface.queryClass query) index) =
      ledgerCost kind query := by
  cases query with
  | inl query =>
    cases query with
    | inl coin =>
      simp [Fin.sum_univ_succ, nativeLedgerCost, nativeLedgerCaps, ledgerCost, core_cost_at,
        RegistrationNativeLedgerCaps.coreKind, RegistrationNativeInterface.queryClass,
        RegistrationNativeInterface.eraseQuery, RegistrationNativeInterface.eraseCore,
        PqxdhDeploymentCompileBudget.commandKind, PqxdhDeploymentInterface.queryClass,
        PqxdhDeploymentCompileSecrecy.wrapCost, PqxdhRecordLiftBudget.recordCost]
    | inr command =>
      cases command <;> cases kind <;>
        simp [Fin.sum_univ_succ, nativeLedgerCost, nativeLedgerCaps, ledgerCost, core_cost_at,
          RegistrationNativeLedgerCaps.coreKind, RegistrationNativeInterface.queryClass,
          RegistrationNativeInterface.eraseQuery, RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand,
          PqxdhDeploymentCompileBudget.commandKind, PqxdhDeploymentInterface.queryClass,
          PqxdhDeploymentCompileSecrecy.wrapCost, PqxdhRecordLiftBudget.recordCost]
  | inr secrecy =>
    cases secrecy <;> cases kind <;>
      simp [Fin.sum_univ_succ, nativeLedgerCost, nativeLedgerCaps, ledgerCost, core_cost_at,
        RegistrationNativeInterface.queryClass, RegistrationNativeInterface.eraseQuery,
        PqxdhDeploymentInterface.queryClass, PqxdhDeploymentCompileSecrecy.wrapCost,
        PqxdhRecordLiftBudget.recordCost]

/-- The actual original ledger supplies aggregate one-send caps at any entering ledger. Its all-state interpreter step is local algebra, to be supplied internally by the concrete client. -/
theorem native_ledger_class (kind : QueryClass)
    (impl : QueryImpl RegistrationNativeInterface.Spec (StateT S (OracleComp ServiceSpec)))
    (nativeStep : ∀ request before, ((impl request).run before).IsQueryBoundP
      (servicePredicate kind) (coreCost kind (RegistrationNativeLedgerCaps.coreKind request)))
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativeInterface.FullSpec.Domain) (ledger : RegistrationNativeLedger.State) (before : S) :
    ((simulateQ impl ((RegistrationNativeLedger.handler crypto codec serverKid bounds query).run ledger)).run before).IsQueryBoundP
      (servicePredicate kind) (ledgerCost kind query) := by
  rw [← native_ledger_sum kind bounds query]
  exact FinitePartitionQueryBounds.weighted_bound nativeLedgerClass (nativeLedgerCost kind)
    (nativeLedgerCaps bounds (RegistrationNativeInterface.queryClass query)) impl (servicePredicate kind)
    ((RegistrationNativeLedger.handler crypto codec serverKid bounds query).run ledger)
    (native_ledger_caps crypto codec serverKid bounds query ledger)
    (fun request current => by
      rw [← native_ledger_cost_eq]
      exact nativeStep request current) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ledgerCost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ledgerCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.native_ledger_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.native_ledger_class

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ledgerCost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.coreCost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.native_ledger_class includes [
  BeaconcryptCore.Computational.RegistrationNativeLedgerCaps.step_bound,
  BeaconcryptCore.Computational.RegistrationNativeLedgerRecordBounds.step_bound,
  BeaconcryptCore.Computational.FinitePartitionQueryBounds.weighted_bound]
