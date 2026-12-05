-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLowClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLedgerCompile
/-! The canonical legacy ledger can accompany the new public monitor without changing its program. The old ledger remains private analysis state for this sibling observation; the public challenge tape retains both alternatives, while the selected original Build operand is visible only to the actual source callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLedger
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Spec)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor)
open RegistrationNativePlatformPublicAdapterInitialPayloadLowClient (Low fullCore)
variable {Reader Response A : Type}

private theorem core_program (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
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

/-- Ordinary native callbacks preserve their complete adaptive computation when only legacy ledger bookkeeping is erased. -/
theorem wrap_core (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp RegistrationNativeInterface.Spec A) :
    Prod.fst <$> RegistrationNativeLedger.wrap crypto codec serverKid bounds
      (simulateQ fullCore work) = work :=
  core_program crypto codec serverKid bounds work RegistrationNativeLedger.empty

private theorem low_query (query : Low.Domain) :
    simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query) = (Low.query query : OracleComp Low _) := by
  cases query with
  | inl query => exact RegistrationNativePlatformPublicAdapterLedgerCompile.original query
  | inr query => cases query with
    | serverSend key bytes oversized | beaconSend key bytes oversized =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_right oversized]

/-- Lowering the actual native embedding recovers every original LowSpec operand, including oversized refusal commands. -/
theorem low_roundtrip (work : OracleComp Low A) :
    simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
      (simulateQ RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter work) = work := by
  induction work using OracleComp.inductionOn with
  | pure answer => simp only [simulateQ_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    rw [low_query]
    exact bind_congr ih

/-- The complete canonical public compiler runs exactly the new private-application monitor after erasing only the legacy analysis ledger. -/
theorem program (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (bit : Bool) (work : OracleComp Spec A) (before : Monitor) :
    Prod.fst <$> RegistrationNativePlatformPublicAdapterLedgerCompile.program crypto codec serverKid bounds .P
      (RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient.compile bit work before) =
      RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.compile bit work before := by
  unfold RegistrationNativePlatformPublicAdapterLedgerCompile.program
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient.compile_native, ←simulateQ_map,
    ←RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.compile_native,
    RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.native, QueryImpl.simulateQ_compose, wrap_core]
  exact low_roundtrip _

/-- Freezing an already public startup value in the result adds no source call or ledger effect. -/
theorem compile_map {B : Type} (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (project : A → B) (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient.Surface A) :
    RegistrationNativePlatformPublicAdapterLedgerCompile.program crypto codec serverKid bounds .P (project <$> work) =
      Prod.map project id <$> RegistrationNativePlatformPublicAdapterLedgerCompile.program crypto codec serverKid bounds .P work := by
  simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.program,
    RegistrationNativePlatformPublicAdapterInterface.compile, RegistrationNativeInterface.asModeO,
    RegistrationNativeLedger.wrap, simulateQ_map, StateT.run_map]
  rfl

/-- The complete terminal observation freezes the same startup value and reads the new monitor, with no selected-input leakage through the old ledger. -/
theorem observe_program (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (publication : RegistrationNativeExperiment.Public) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (bit : Bool) (work : OracleComp Spec A) (before : Monitor)
    (event : RegistrationNativeExperiment.Public × (A × Monitor) → Bool) :
    (fun result => event result.1) <$>
      RegistrationNativePlatformPublicAdapterLedgerCompile.program crypto codec publication.serverKeyId bounds .P
        ((fun result => (publication, result)) <$>
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicClient.compile bit work before) =
      (fun result => event (publication, result)) <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.compile bit work before := by
  rw [compile_map, Functor.map_map]
  have observed := congrArg (Functor.map (fun result => event (publication, result)))
    (program crypto codec publication.serverKeyId bounds bit work before)
  simpa only [Functor.map_map, Function.comp_apply, Prod.map] using observed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLedger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLedger.wrap_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLedger.wrap_core

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLedger.low_roundtrip' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLedger.low_roundtrip

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLedger.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLedger.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLedger.compile_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLedger.compile_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLedger.observe_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLedger.observe_program
