-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame
/-! Private challenge markers remain in the actual production parser tree when only the write-only old ledger is removed. The restriction to native core calls is proved from the actual production monitor, so legacy test/fresh execution is not changed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarked
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Native Monitor)
variable {A : Type}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

/-- An actual native core callback forwards its original reply through the real raw parser and cannot inspect an earlier legacy ledger. -/
theorem original_core (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativeInterface.Spec.Domain) (before : RegistrationNativeLedger.State) :
    Prod.fst <$> (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.original crypto wire serverKid bounds (.inl query)).run before =
      RegistrationNativeInterface.project .P (.inl query) <$> RegistrationNativeRawAdapter.adapter wire query := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.original, QueryImpl.apply_compose,
    RegistrationNativeInterface.observe_project, simulateQ_map, map_apply, QueryImpl.mapStateTBase,
    StateT.run, StateT.mk, RegistrationNativeLedger.handler, simulateQ_map, simulateQ_spec_query, Functor.map_map, Prod.map, id_eq]

/-- The actual ordinary monitor callback contains no legacy secrecy call, including its private Finish result branch. -/
theorem ordinary_no_secrecy
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain) (before : Monitor) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary query).run before).IsQueryBoundP
      (fun query => query.isRight) 0 := by
  rcases query with coin | command
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary,
      RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.network,
      RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.nativeQuery, StateT.run,
      isQueryBoundP_map_iff, isQueryBoundP_query_iff, Sum.isRight_inl, Bool.false_eq_true, false_implies]
  · cases command <;>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary,
        RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.network,
        RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.nativeQuery, StateT.run,
        isQueryBoundP_map_iff, isQueryBoundP_query_iff, Sum.isRight_inl, Bool.false_eq_true, false_implies,
        isQueryBoundP_query_bind_iff, isQueryBoundP_pure, not_false_eq_true, true_or, true_and]
    all_goals exact fun _ => True.intro

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarked.original_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarked.original_core
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarked.ordinary_no_secrecy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarked.ordinary_no_secrecy
