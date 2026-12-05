-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow
/-! Exact execution order of the private lower wrapper. The backend returned by Get is passed to the actual indexed callback; the law makes no claim that an arbitrary Get preserves backend state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec)
variable {n : Nat} {KemSK S : Type} {source : RegistrationNativeMldsa.Source}

/-- The exact original reply and full private state follow one Get and one indexed callback, including all absent/failure replies. -/
theorem run_source (implementation : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK)) (StateT S ProbComp))
    (currentScope : Option Scope) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : ClientState n source KemSK) (backend : S) :
    (simulateQ implementation ((clientLow currentScope query).run before)).run backend = (do
      let opened ← (implementation (.inl (.inr (.inl ())))).run backend
      let called ← (implementation (.inl (.inl (opened.1.parsedAccepts, query)))).run opened.2
      pure ((called.1.1, afterLow currentScope query called.1.1 called.1.2 opened.1 before), called.2)) := by
  simp only [clientLow, getClient, StateT.run, simulateQ_bind, simulateQ_spec_query, simulateQ_pure]
  rfl


#guard_full_output_values RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.note includes [
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.isSend,
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner]
#guard_full_output_values RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow includes [
  RegistrationNativePlatformPublicAdapterLiveFsServerView.clientUpdate,
  RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.note,
  RegistrationNativePlatformPublicAdapterLiveDisclosure.tick]
#guard_full_output_values RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow excludes [
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected,
  RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.rootsOf]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.run_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.run_source
