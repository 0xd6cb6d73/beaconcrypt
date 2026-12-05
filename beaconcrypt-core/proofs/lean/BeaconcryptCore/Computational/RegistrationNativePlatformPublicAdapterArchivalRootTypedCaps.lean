-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeaconCaps
/-! Actual root-aware typed callbacks retain the original per-create private allowance and zero private-key reveals for every source, root and public-HMAC reply. Adaptive post queries add no private KEM capability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTypedCaps
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeKemBeaconFootprint (Kind)
open RegistrationNativePlatformPublicAdapterArchivalRootCapabilities (predicate embed_bound)
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The actual current typed callback retains exactly its one-per-create allowance; every other method is quiet under arbitrary root/HMAC replies. -/
theorem typed_step (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (kind : Kind) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks wire query).IsQueryBoundP
      (predicate (KemSK := KemSK) kind) (if kind = .create ∧ RegistrationNativeRawAdapter.kind query = 1 then 1 else 0) := by
  cases query with
  | inl coin => exact embed_bound kind _ _ (RegistrationNativePlatformPublicAdapterArchivalKemCaps.typed_step setup checks wire kind _)
  | inr command =>
    cases command
    case accept packet =>
      simpa [RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler, RegistrationNativeRawAdapter.kind] using
        RegistrationNativePlatformPublicAdapterArchivalRootServerCaps.typed_zero (n := n) (source := source) (E := E) (KemSK := KemSK) checks kind packet
    case finish owner packet =>
      simpa [RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler, RegistrationNativeRawAdapter.kind] using
        RegistrationNativePlatformPublicAdapterArchivalRootBeaconCaps.finish_client_zero (n := n) (source := source) (E := E) setup kind
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) owner packet
    case hmac key message =>
      simp [RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler, RegistrationNativeRawAdapter.kind,
        predicate, isQueryBoundP_query_iff]
    all_goals exact embed_bound kind _ _ (RegistrationNativePlatformPublicAdapterArchivalKemCaps.typed_step setup checks wire kind _)

/-- Arbitrary adaptive current typed programs retain their source-derived indexed creation/reveal allowance. -/
theorem typed_bound (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (kind : Kind) (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value) (cap : Nat)
    (bounded : work.IsQueryBoundP (fun query => kind = .create ∧ RegistrationNativeRawAdapter.kind query = 1) cap) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks wire) work).IsQueryBoundP
      (predicate (KemSK := KemSK) kind) cap :=
  RawCtxSourceOpen.simulate_bound _ _ _ _ cap bounded (typed_step setup checks wire kind)

/-- Adaptive post root-table HMAC, shared-cache hash and public coins cannot create or reveal a private KEM key. -/
theorem post_zero (setup : Setup base KemSK) (kind : Kind)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Value) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootClient.post (n := n) (source := source) (E := E) setup) work).IsQueryBoundP
      (predicate (KemSK := KemSK) kind) 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ _ 0 (isQueryBoundP_false work 0)
  intro query
  cases query with
  | inl coin =>
    apply embed_bound kind _ 0
    simpa only [simulateQ_spec_query] using RegistrationNativePlatformPublicAdapterArchivalKemCaps.post_zero setup kind
      (RegistrationNativePlatformPublicAdapterArchivalPost.Spec.query (.inl coin))
  | inr query =>
    cases query with
    | hmac key message => simp [RegistrationNativePlatformPublicAdapterArchivalRootClient.post, predicate, isQueryBoundP_query_iff]
    | hash bytes =>
      apply embed_bound kind _ 0
      simpa only [simulateQ_spec_query] using RegistrationNativePlatformPublicAdapterArchivalKemCaps.post_zero setup kind
        (RegistrationNativePlatformPublicAdapterArchivalPost.Spec.query (.inr (.hash bytes)))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTypedCaps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTypedCaps.typed_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTypedCaps.typed_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTypedCaps.typed_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTypedCaps.typed_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTypedCaps.post_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTypedCaps.post_zero
