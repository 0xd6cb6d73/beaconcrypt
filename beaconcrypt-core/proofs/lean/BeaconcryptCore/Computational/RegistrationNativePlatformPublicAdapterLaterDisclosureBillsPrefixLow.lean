-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsPrefixTyped
/-! Original raw parsing and Slice admission emit at most one actual typed callback. Their complete native Word fee follows from the checked typed source table, including malformed and refused inputs. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open RegistrationNativePlatformPublicExternalCaps (Caps)
open PqxdhRecordLiftCtxProgramBounds (Weighted)
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
private theorem raw_total (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeInterface.Spec.Domain) :
    (RegistrationNativeRawAdapter.adapter wire query).IsTotalQueryBound 1 := by
  cases query with
  | inl coin => simp [RegistrationNativeRawAdapter.adapter, IsTotalQueryBound, isQueryBound_query_iff]
  | inr command =>
    cases command <;> simp only [RegistrationNativeRawAdapter.adapter]
    all_goals repeat split
    all_goals first
      | trivial
      | simp_all [IsTotalQueryBound, isQueryBound_map_iff, isQueryBound_query_iff]
private theorem low_total (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query).IsTotalQueryBound 1 := by
  rcases query with (coin | command) | refused
  · simp [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
      RegistrationNativePlatformPublicAdapterInterface.adapter, IsTotalQueryBound, isQueryBound_query_iff]
  · simp [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
      RegistrationNativePlatformPublicAdapterInterface.adapter, IsTotalQueryBound, isQueryBound_query_iff]
  · cases refused <;> simp [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
      IsTotalQueryBound, isQueryBound_query_iff]
private theorem constant_fee {J : Type} {oracle : OracleSpec J} (work : OracleComp oracle Value)
    (fee : Nat) (bounded : work.IsTotalQueryBound 1) : Weighted (fun _ => fee) work fee := by
  simpa only [ite_true, Nat.mul_one] using PqxdhRecordLiftCtxProgramBounds.weighted_indicator
    (fun _ => True) fee work 1 ((isQueryBoundP_true_iff _ _).mpr bounded)
/-- Actual raw parsing preserves the complete typed native Word allowance and every malformed-input outcome. -/
theorem prefix_raw_fee (qSign : Nat) (caps : Caps) (qKeygen qEncap : Nat)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeInterface.Spec.Domain) :
    Weighted (PrefixWordCost qSign caps qKeygen qEncap)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E)
        setup checks wire) (RegistrationNativeRawAdapter.adapter wire query))
      (PrefixCallbackFee qSign caps qKeygen qEncap) :=
  PqxdhRecordLiftCtxProgramBounds.weighted_simulate (fun _ => PrefixCallbackFee qSign caps qKeygen qEncap) _ _ _ _
    (constant_fee _ _ (raw_total wire query)) (prefix_typed_fee qSign caps qKeygen qEncap setup checks wire)
/-- The actual complete low callback compiles original Slice admission and raw parsing without adding a source callback or a caller fee premise. -/
theorem prefix_low_fee (qSign : Nat) (caps : Caps) (qKeygen qEncap : Nat)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    Weighted (PrefixWordCost qSign caps qKeygen qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free (n := n) (source := source) (E := E) setup checks query)
      (PrefixCallbackFee qSign caps qKeygen qEncap) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordTyped.free
  rw [← QueryImpl.simulateQ_compose]
  exact PqxdhRecordLiftCtxProgramBounds.weighted_simulate (fun _ => PrefixCallbackFee qSign caps qKeygen qEncap) _ _ _ _
    (constant_fee _ _ (low_total query))
    (prefix_raw_fee qSign caps qKeygen qEncap setup checks RegistrationNativeConcreteCodec.wire)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_raw_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_raw_fee
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_low_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_low_fee
