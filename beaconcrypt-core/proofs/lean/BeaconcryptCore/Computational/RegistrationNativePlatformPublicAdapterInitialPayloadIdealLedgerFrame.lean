-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower
/-! The production initial-payload extension emits only original native core calls. Its legacy analysis ledger is write-only, even when it records exact legitimate Finish plaintexts. Removing that ledger retains the entire free native/parser computation and every callback reply; legacy test/fresh endpoints keep their original semantics. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Native Monitor)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Spec)
open RegistrationNativePlatformPublicAdapterInitialPayloadLowClient (fullCore)
variable {A Reader Response : Type}

noncomputable def core (bit : Bool) (work : OracleComp Spec A) (before : Monitor) :
    OracleComp RegistrationNativeInterface.Spec (A × Monitor) :=
  simulateQ RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter
    (RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.compile bit work before)

/-- The actual entire NativeClient compiler factors through an interface with no legacy secrecy constructor. -/
theorem native_core (bit : Bool) (work : OracleComp Spec A) (before : Monitor) :
    RegistrationNativeInterface.asModeO .P
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work before) =
      simulateQ fullCore (core bit work before) := by
  rw [← RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.compile_native]
  exact QueryImpl.simulateQ_compose _ _ _

/-- The production extension makes zero legacy test/fresh queries, for arbitrary adaptive client continuations and private monitor histories. -/
theorem no_secrecy (bit : Bool) (work : OracleComp Spec A) (before : Monitor) :
    (RegistrationNativeInterface.asModeO .P
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work before)).IsQueryBoundP
        (fun query => query.isRight) 0 := by
  rw [native_core]
  apply RawCtxSourceOpen.simulate_bound fullCore (fun _ => False) _ _ 0
  · exact isQueryBoundP_false _ _
  · intro query
    simp only [fullCore, isQueryBoundP_query_iff, Sum.isRight_inl, Bool.false_eq_true, false_implies]

/-- Original core calls never inspect their incoming legacy ledger, retaining the exact adaptive free query tree after erasure. -/
theorem core_program (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp RegistrationNativeInterface.Spec A) (before : RegistrationNativeLedger.State) :
    Prod.fst <$> (simulateQ (RegistrationNativeLedger.handler crypto codec serverKid bounds)
      (simulateQ fullCore work)).run before = work := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure answer => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, fullCore, StateT.run_bind, map_bind]
    rw [RegistrationNativeLedger.query_forward, bind_map_left]
    apply bind_congr
    intro reply
    exact ih reply (RegistrationNativeLedger.record before ⟨.inl query, reply⟩)

/-- Every actual initial-payload NativeClient program erases the write-only old ledger from any starting legacy history, including private Finish copies. -/
theorem native_program (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (bit : Bool) (work : OracleComp Spec A) (monitor : Monitor) (before : RegistrationNativeLedger.State) :
    Prod.fst <$> (simulateQ (RegistrationNativeLedger.handler crypto codec serverKid bounds)
      (RegistrationNativeInterface.asModeO .P
        (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor))).run before =
      core bit work monitor := by
  rw [native_core]
  exact core_program crypto codec serverKid bounds _ before

/-- The complete actual typed parser/compiler also erases only this legacy ledger; all source parsing and native outcome branches remain in the executable program. -/
theorem typed_program (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (bit : Bool) (work : OracleComp Spec A) (monitor : Monitor) :
    Prod.fst <$> RegistrationNativeFullCompiler.compile crypto wire serverKid bounds .P
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor) =
      RegistrationNativeRawAdapter.compile wire (core bit work monitor) := by
  simp only [RegistrationNativeFullCompiler.compile, RegistrationNativeRawAdapter.compile,
    RegistrationNativeLedger.wrap, ← simulateQ_map]
  rw [native_program]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame.native_core' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame.native_core
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame.no_secrecy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame.no_secrecy
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame.core_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame.core_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame.native_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame.native_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame.typed_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame.typed_program
