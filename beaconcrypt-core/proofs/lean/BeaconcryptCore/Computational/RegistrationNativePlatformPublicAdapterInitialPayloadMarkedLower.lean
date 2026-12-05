-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient
import BeaconcryptCore.Computational.RegistrationNativeFullCompiler
/-! The private challenge marker crosses the actual native raw parser and original secrecy ledger unchanged. Its erasure is the existing FullCompiler, including the complete ledger and every failed parse. This layer supplies no source method equality premise and draws no marker randomness. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Native Monitor)
open RegistrationNativeWire (Wire ledgerCodec)
variable {A : Type}

abbrev Typed := RegistrationNativeRawAdapter.TypedSpec + (Bool →ₒ Unit)

def typed : QueryImpl RegistrationNativeRawAdapter.TypedSpec (OracleComp Typed) := fun query => Typed.query (.inl query)
def forget : QueryImpl Typed (OracleComp RegistrationNativeRawAdapter.TypedSpec)
  | .inl query => RegistrationNativeRawAdapter.TypedSpec.query query
  | .inr _ => pure ()

noncomputable def original (crypto : Pqxdh.Crypto) (wire : Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) :
    QueryImpl Native (StateT RegistrationNativeLedger.State (OracleComp RegistrationNativeRawAdapter.TypedSpec)) :=
  (RegistrationNativeRawAdapter.adapter wire |>.mapStateTBase (RegistrationNativeLedger.handler crypto (ledgerCodec wire) serverKeyId bounds)) ∘ₛ
    RegistrationNativeInterface.observeFull

noncomputable def handler (crypto : Pqxdh.Crypto) (wire : Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) :
    QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec
      (StateT RegistrationNativeLedger.State (OracleComp Typed))
  | .inl query => fun before => simulateQ typed ((original crypto wire serverKeyId bounds query).run before)
  | .inr active => fun before => do
      let _ ← (Typed.query (.inr active) : OracleComp Typed Unit)
      pure ((), before)

noncomputable def unmarked (crypto : Pqxdh.Crypto) (wire : Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) :
    QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec
      (StateT RegistrationNativeLedger.State (OracleComp RegistrationNativeRawAdapter.TypedSpec))
  | .inl query => original crypto wire serverKeyId bounds query
  | .inr _ => pure ()

noncomputable def compile (crypto : Pqxdh.Crypto) (wire : Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec A) :
    OracleComp Typed (A × RegistrationNativeLedger.State) :=
  (simulateQ (handler crypto wire serverKeyId bounds) work).run RegistrationNativeLedger.empty

private theorem typed_erases {X : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec X) :
    simulateQ forget (simulateQ typed work) = work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, typed, forget]
    apply bind_congr
    intro reply
    exact ih reply

/-- The native parser/ledger compiler is the original FullCompiler, before any marker is introduced. -/
theorem original_source (crypto : Pqxdh.Crypto) (wire : Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (work : OracleComp Native A) :
    (simulateQ (original crypto wire serverKeyId bounds) work).run RegistrationNativeLedger.empty =
      RegistrationNativeFullCompiler.compile crypto wire serverKeyId bounds .P work := by
  simp only [original, QueryImpl.simulateQ_compose]
  rw [← QueryImpl.simulateQ_mapStateTBase_run]
  rfl

/-- Every marked native callback has exactly the original parser/ledger behavior after private markers are erased. -/
theorem query_erases (crypto : Pqxdh.Crypto) (wire : Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec.Domain) (before : RegistrationNativeLedger.State) :
    simulateQ forget ((handler crypto wire serverKeyId bounds query).run before) =
      (unmarked crypto wire serverKeyId bounds query).run before := by
  cases query with
  | inl query => exact typed_erases _
  | inr active =>
    simp only [handler, unmarked, StateT.run, simulateQ_bind, simulateQ_spec_query, forget, pure_bind, simulateQ_pure]
    rfl

/-- Complete adaptive marked programs retain the entire native ledger after erasure. -/
theorem program_erases (crypto : Pqxdh.Crypto) (wire : Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec A) (before : RegistrationNativeLedger.State) :
    simulateQ forget ((simulateQ (handler crypto wire serverKeyId bounds) work).run before) =
      (simulateQ (unmarked crypto wire serverKeyId bounds) work).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [query_erases]
    apply bind_congr
    rintro ⟨reply, after⟩
    exact ih reply after

private theorem unmarked_compose (crypto : Pqxdh.Crypto) (wire : Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) :
    unmarked crypto wire serverKeyId bounds =
      original crypto wire serverKeyId bounds ∘ₛ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forget := by
  funext query
  cases query with
  | inl query => simp only [unmarked, QueryImpl.apply_compose,
      RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forget, simulateQ_spec_query]
  | inr active => simp only [unmarked, QueryImpl.apply_compose,
      RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forget, simulateQ_pure]

/-- Marker erasure gives the actual existing FullCompiler with its unchanged native parser and entire ledger. -/
theorem compile_erases (crypto : Pqxdh.Crypto) (wire : Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec A) :
    simulateQ forget (compile crypto wire serverKeyId bounds work) =
      RegistrationNativeFullCompiler.compile crypto wire serverKeyId bounds .P
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forget work) := by
  rw [compile, program_erases, unmarked_compose, QueryImpl.simulateQ_compose, original_source]

/-- The marked public initial-payload compiler has exactly the original unmarked native/typed/ledger program. -/
theorem initial_source (crypto : Pqxdh.Crypto) (wire : Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A) (before : Monitor) :
    simulateQ forget (compile crypto wire serverKeyId bounds
      (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work before)) =
      RegistrationNativeFullCompiler.compile crypto wire serverKeyId bounds .P
        (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work before) := by
  rw [compile_erases, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile_erases]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.original_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.original_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.query_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.query_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.program_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.program_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.initial_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.initial_source
