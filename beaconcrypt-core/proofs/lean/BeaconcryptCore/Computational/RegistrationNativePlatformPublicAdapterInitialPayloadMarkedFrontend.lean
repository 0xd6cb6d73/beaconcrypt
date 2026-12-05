-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker
/-! Trusted admitted-challenge markers pass through the current typed frontend compiler to its actual masked backend demand. Erasing them preserves the entire frontend state and original typed native/ledger program. The generic operational transport takes an executable frontend interpreter, with no source-run, honesty or secrecy equality premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend
variable {n : Nat} {KemSK S A : Type}
abbrev Original (n : Nat) (KemSK : Type) := RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK
abbrev Spec (n : Nat) (KemSK : Type) := RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK

def forward : QueryImpl (Original n KemSK) (OracleComp (Spec n KemSK)) := fun query => (Spec n KemSK).query (.inl query)
def forget : QueryImpl (Spec n KemSK) (OracleComp (Original n KemSK))
  | .inl query => (Original n KemSK).query query
  | .inr _ => pure ()

def handler (front : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT S (OracleComp (Original n KemSK)))) :
    QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed (StateT S (OracleComp (Spec n KemSK)))
  | .inl query => fun before => simulateQ forward ((front query).run before)
  | .inr active => fun before => do
      let _ ← ((Spec n KemSK).query (.inr active) : OracleComp (Spec n KemSK) Unit)
      pure ((), before)

def unmarked (front : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT S (OracleComp (Original n KemSK)))) :
    QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed (StateT S (OracleComp (Original n KemSK)))
  | .inl query => front query
  | .inr _ => pure ()

def compile (front : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT S (OracleComp (Original n KemSK))))
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A) (before : S) :
    OracleComp (Spec n KemSK) (A × S) := (simulateQ (handler front) work).run before

private theorem forward_erases {X : Type} (work : OracleComp (Original n KemSK) X) :
    simulateQ forget (simulateQ forward work) = work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, forward, forget]
    apply bind_congr
    intro reply
    exact ih reply

/-- A trusted marker does not change the typed callback or the complete frontend state. -/
theorem query_erases (front : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT S (OracleComp (Original n KemSK))))
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Domain) (before : S) :
    simulateQ forget ((handler front query).run before) = (unmarked front query).run before := by
  cases query with
  | inl query => exact forward_erases _
  | inr active =>
    simp only [handler, unmarked, StateT.run, simulateQ_bind, simulateQ_spec_query, forget, pure_bind, simulateQ_pure]
    rfl

private theorem program_erases (front : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT S (OracleComp (Original n KemSK))))
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A) (before : S) :
    simulateQ forget (compile front work before) = (simulateQ (unmarked front) work).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [compile, simulateQ_pure, StateT.run_pure]
  | query_bind query next ih =>
    simp only [compile, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [query_erases]
    apply bind_congr
    rintro ⟨reply, after⟩
    exact ih reply after

private theorem unmarked_compose (front : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT S (OracleComp (Original n KemSK)))) :
    unmarked front = front ∘ₛ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget := by
  funext query
  cases query with
  | inl query => simp only [unmarked, QueryImpl.apply_compose,
      RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget, simulateQ_spec_query]
  | inr active => simp only [unmarked, QueryImpl.apply_compose,
      RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget, simulateQ_pure]

/-- Erasing markers gives exactly the original typed program through the supplied executable frontend, including every refused parse and terminal native result. -/
theorem compile_erases (front : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT S (OracleComp (Original n KemSK))))
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A) (before : S) :
    simulateQ forget (compile front work before) =
      (simulateQ front (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work)).run before := by
  rw [program_erases, unmarked_compose, QueryImpl.simulateQ_compose]

/-- The whole marked initial-payload client has the unchanged actual native/typed/ledger/frontend continuation after marker erasure. -/
theorem initial_source (front : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT S (OracleComp (Original n KemSK))))
    (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (monitor : RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor) (before : S) :
    simulateQ forget (compile front
      (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile crypto wire serverKeyId bounds
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work monitor)) before) =
      (simulateQ front (RegistrationNativeFullCompiler.compile crypto wire serverKeyId bounds .P
        (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor))).run before := by
  rw [compile_erases, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.initial_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.query_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.query_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.initial_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.initial_source
