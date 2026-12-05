-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedQueries
/-! The actual marked parser can forget its write-only legacy ledger while retaining every private Build marker and all native callback results. The production compiler's zero-secrecy source theorem discharges the restriction internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedSource
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor)
open RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient (Spec)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedQueries (IsSecrecy)
variable {A : Type}

noncomputable def direct (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    QueryImpl Spec (OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed) :=
  fun query => Prod.fst <$>
    (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto wire serverKid bounds query).run RegistrationNativeLedger.empty

/-- The original native core and literal private-marker parser leaves have the same complete query tree after removing any earlier legacy history. -/
theorem query_source (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : Spec.Domain) (before : RegistrationNativeLedger.State) (excluded : ¬ IsSecrecy query) :
    Prod.fst <$> (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto wire serverKid bounds query).run before =
      direct crypto wire serverKid bounds query := by
  rcases query with (core | secrecy) | active
  · have actual := (RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarked.original_core crypto wire serverKid bounds core before).trans
      (RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarked.original_core crypto wire serverKid bounds core RegistrationNativeLedger.empty).symm
    have transported := congrArg (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.typed) actual
    simp only [direct, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler, StateT.run,
      simulateQ_map] at transported ⊢
    convert transported using 1 <;> rfl
  · exact (excluded rfl).elim
  · simp only [direct, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler, StateT.run,
      map_bind, map_pure]

/-- A core-only marked adaptive tree has exactly the same native and marker computation after its complete old ledger is removed. -/
theorem program_source (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp Spec A) (before : RegistrationNativeLedger.State)
    (bounded : work.IsQueryBoundP IsSecrecy 0) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto wire serverKid bounds) work).run before =
      simulateQ (direct crypto wire serverKid bounds) work := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    have excluded : ¬ IsSecrecy query := bounded.1.resolve_right (Nat.not_lt_zero _)
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    trans ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto wire serverKid bounds query).run before >>= fun result =>
      simulateQ (direct crypto wire serverKid bounds) (next result.1))
    · apply bind_congr
      rintro ⟨reply, after⟩
      exact ih reply after (by simpa only [Nat.zero_sub, ite_self] using bounded.2 reply)
    · have transported := congrArg (fun action => action >>= fun reply =>
        simulateQ (direct crypto wire serverKid bounds) (next reply))
          (query_source crypto wire serverKid bounds query before excluded)
      simpa only [bind_map_left] using transported

/-- The actual complete production compiler discharges the zero-secrecy restriction internally while retaining the original admitted-Build marker pair, private monitor and every native reply. -/
theorem initial_source (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A) (before : Monitor) :
    Prod.fst <$> RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile crypto wire serverKid bounds
      (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work before) =
      simulateQ (direct crypto wire serverKid bounds)
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work before) :=
  program_source crypto wire serverKid bounds _ RegistrationNativeLedger.empty
    (RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedQueries.program_source bit work before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedSource.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedSource.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedSource.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedSource.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedSource.initial_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedSource.initial_source
