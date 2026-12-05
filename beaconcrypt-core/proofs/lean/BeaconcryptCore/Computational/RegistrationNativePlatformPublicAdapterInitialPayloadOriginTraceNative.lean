-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceCompiler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceInvariant
import BeaconcryptCore.Computational.RegistrationNativeFullCompiler
/-! The complete original native execution of the literal initial-payload client retains the same actual frozen pre-Build designation prefix. The free compiler's structural invariant is transferred through the original raw/typed source interpretation by supported execution. No caller transcript/effect equality or source callback frame is supplied. This is bookkeeping support transport, not a probability comparison. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceNative
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor compile)
open RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceInvariant (Invariant)
variable {Reader Response A S : Type}
variable (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)

/-- The actual original native ledger wrapper derives the exact current/frozen public designation prefix internally. -/
theorem wrapped (bit : Bool) (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (result : (A × Monitor) × RegistrationNativeLedger.State)
    (supported : result ∈ support (RegistrationNativeLedger.wrap crypto codec serverKid bounds
      (RegistrationNativeInterface.asModeO .P (compile bit work {})))) : Invariant (result.1.2, result.2) := by
  have paired : (result.1.1, (result.1.2, result.2)) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace.handler crypto codec serverKid bounds bit) work).run
        ({}, RegistrationNativeLedger.empty)) := by
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceCompiler.wrapped_source, support_map]
    exact ⟨result, supported, rfl⟩
  exact RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceInvariant.program
    crypto codec serverKid bounds bit work _ _ RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceInvariant.empty paired

variable (wire : RegistrationNativeWire.Wire)
variable (typed : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT S ProbComp))

omit codec in
/-- Every supported full original native source run retains the exact original selected public prefix, for all callback replies and poststates. -/
theorem native (bit : Bool) (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (before : S) (result : (A × Monitor) × (RegistrationNativeLedger.State × S))
    (supported : result ∈ support (RegistrationNativeFullCompiler.run crypto wire serverKid bounds typed .P (compile bit work {}) before)) :
    Invariant (result.1.2, result.2.1) := by
  rw [RegistrationNativeFullCompiler.run, RegistrationNativeFullCompiler.handler, RegistrationNativeLedger.run_wrap, support_map] at supported
  obtain ⟨inner, reached, same⟩ := supported
  cases same
  apply wrapped crypto (RegistrationNativeWire.ledgerCodec wire) serverKid bounds bit work inner.1
  apply OracleComp.support_simulateQ_run'_subset (RegistrationNativeRawAdapter.handler wire typed) _ before
  rw [StateT.run'_eq, support_map]
  exact Set.mem_image_of_mem Prod.fst reached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceNative.wrapped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceNative.wrapped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceNative.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceNative.native
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceNative
