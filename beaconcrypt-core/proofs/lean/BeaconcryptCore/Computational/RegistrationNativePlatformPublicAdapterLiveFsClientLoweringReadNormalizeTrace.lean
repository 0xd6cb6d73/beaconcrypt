-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize
/-! Collector operations commute with erasing only stored copies of the private pool transcript. Query tags, opening snapshots, positions and every optional root reply are preserved. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize
variable {n : Nat} {KemSK P E : Type} {source : RegistrationNativeMldsa.Source}

/-- Entering an actual callback captures the projected opening at the same callback position. -/
theorem enter_normalize (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (native : RootState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (before : Trace (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    normalizeTrace (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.enter query native before) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.enter query (normalizeRoot native) (normalizeTrace before) := by
  rfl


/-- Every collected root keeps its original optional reply while its two saved backends are projected exactly. -/
theorem record_normalize (query : (RegistrationNativePlatformPublicAdapterLiveFsRootFree.RootSpec
      (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (reply : (RegistrationNativePlatformPublicAdapterLiveFsRootFree.RootSpec
      (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query)
    (native : RootState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (before : Trace (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    normalizeTrace (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.record query reply native before) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.record query reply (normalizeRoot native) (normalizeTrace before) := by
  rcases query with ordinary | (request | publicQuery)
  case inr.inl =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.record,
      normalizeTrace, normalizeRead, List.map_append, List.map_cons, List.map_nil]
  all_goals rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.enter_normalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.enter_normalize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.record_normalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.record_normalize
