-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsInvariant
/-! The four public record commands and both oversized-send constructors preserve the actual opaque invariant through their unchanged raw adapters and per-call observation wrapper. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I E : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)

theorem low_ordinary_inv (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (belongs : queryClass (.low parsed query) = .ordinary) (before : StateH n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option Handle)) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before)
    (supported : result ∈ support ((lowH cfg index parsed query).run before)) :
    InvW cfg.setup.hmac result.2 := by
  rcases query with ((coin | command) | refused)
  · cases belongs
  · cases command <;> try cases belongs
    all_goals
      simp only [lowH, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter,
        RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, typedH, runObservedH_lift, support_map] at supported
      obtain ⟨actual, first, rfl⟩ := supported
      exact record_inv cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route _ before _ prior first
  · cases refused
    all_goals
      simp only [lowH, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, typedH, runObservedH_lift, support_map] at supported
      obtain ⟨actual, first, rfl⟩ := supported
      exact record_inv cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route _ before _ prior first

theorem low_ordinary_inv_simulated (service : QueryImpl CellSpec ProbComp) (parsed : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (belongs : queryClass (.low parsed query) = .ordinary) (before : StateH n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option Handle)) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before)
    (supported : result ∈ support (simulateQ service ((lowH cfg index parsed query).run before))) :
    InvW cfg.setup.hmac result.2 :=
  low_ordinary_inv cfg index parsed query belongs before result prior
    (PqxdhDeploymentEnvironment.support_simulateQ_subset service _ supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.low_ordinary_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.low_ordinary_inv
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.low_ordinary_inv_simulated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.low_ordinary_inv_simulated
