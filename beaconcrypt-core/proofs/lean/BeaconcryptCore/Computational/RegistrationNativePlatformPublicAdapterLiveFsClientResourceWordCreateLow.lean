-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesServer
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesBeacon
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientClassBills
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps
/-! Actual observed Word compilation preserves the original public constructor allowance; all agreement, post and read routes create no private pool key. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow
open RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates (Creates literal_bound)
open RegistrationNativePlatformPublicAdapterLiveFsClientClassBills (LowKind)
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
private theorem literal_step (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordTyped.LiteralCallback query) :
    (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile
      (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks wire query)
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal setup checks wire query allowed)).IsQueryBoundP
      (Creates (KemSK := KemSK)) (if RegistrationNativeRawAdapter.kind query = 1 then 1 else 0) := by
  exact literal_bound _ _ _ (by
    simpa using (RegistrationNativePlatformPublicAdapterArchivalRootTypedCaps.typed_step
      (n := n) (source := source) (E := E) setup checks wire .create query))
/-- The actual complete typed Word callback charges private births only to the constructor. -/
theorem typed_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E) setup checks wire query).IsQueryBoundP
      (Creates (KemSK := KemSK)) (if RegistrationNativeRawAdapter.kind query = 1 then 1 else 0) := by
  cases query with
  | inl coin => exact literal_step setup checks wire (.inl coin) trivial
  | inr command =>
    cases command with
    | accept packet => exact RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesServer.accept_zero checks packet
    | finish index packet =>
      exact RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesBeacon.finish_zero setup
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) index packet
    | _ => exact literal_step setup checks wire _ (by trivial)

/-- Raw parsing preserves the public constructor-class private birth allowance. -/
theorem raw_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeInterface.Spec.Domain) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E) setup checks wire)
      (RegistrationNativeRawAdapter.adapter wire query)).IsQueryBoundP (Creates (KemSK := KemSK))
      (if RegistrationNativeLedgerCaps.coreKind query = 1 then 1 else 0) :=
  RawCtxSourceOpen.simulate_bound _ (fun selected => RegistrationNativeRawAdapter.kind selected = 1) _ _ _
    (RegistrationNativeRawAdapter.query_bound wire query 1) (typed_bound setup checks wire)

/-- Slice admission and literal raw parsing retain the original low constructor allowance. -/
theorem low_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free (n := n) (source := source) (E := E) setup checks query).IsQueryBoundP
      (Creates (KemSK := KemSK)) (if LowKind 1 query then 1 else 0) := by
  rcases query with query | query
  · cases query <;> simpa only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter,
      simulateQ_spec_query, LowKind, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore] using raw_bound setup checks RegistrationNativeConcreteCodec.wire _
  · cases query <;> simpa only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, simulateQ_spec_query, LowKind,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery] using raw_bound setup checks RegistrationNativeConcreteCodec.wire _

private theorem post_zero (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationNativePlatformPublicAdapterArchivalPost.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordClient.word (n := n) (source := source) (E := E) setup checks (.inr (.inr query))).IsQueryBoundP
      (Creates (KemSK := KemSK)) 0 :=
  literal_bound _ _ 0 (by
    simpa only [simulateQ_spec_query] using
      (RegistrationNativePlatformPublicAdapterArchivalRootTypedCaps.post_zero (n := n) (source := source) (E := E) setup .create
        (RegistrationNativePlatformPublicAdapterArchivalPost.Spec.query query)))

/-- Every actual observed indexed Word callback preserves its original constructor allowance. -/
theorem word_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)).Domain) :
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord (E := E) setup checks query).IsQueryBoundP
      (Creates (KemSK := KemSK))
      (if RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.Active .create query then 1 else 0) := by
  rcases query with ((⟨ordinal, low⟩ | (get | post)) | handle)
  · simpa only [RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.Active,
      RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active,
      RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Creates, LowKind, true_and] using
      (RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.observed_low_bills setup checks ordinal low
        (Creates (n := n) (source := source) (E := E) (KemSK := KemSK)) _).2 (low_bound setup checks low)
  · simp [RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
      RegistrationNativePlatformPublicAdapterArchivalWordClient.word,
      RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
      RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.Active, Creates, isQueryBoundP_query_iff]
  · exact post_zero setup checks post
  · simp [RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
      RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.Active, Creates, isQueryBoundP_query_iff]

/-- Actual adaptive observed Word compilation preserves its original creation cap, including every live reveal. -/
theorem word_program_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)) Value)
    (cap : Nat) (bounded : work.IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.Active (n := n) (source := source) (KemSK := KemSK) .create) cap) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord (E := E) setup checks) work).IsQueryBoundP
      (Creates (KemSK := KemSK)) cap :=
  bounded.simulateQ_of_step
    (fun query counted => by simpa only [counted, ite_true] using word_bound (n := n) (source := source) (E := E) setup checks query)
    (fun query uncounted => by simpa only [uncounted, ite_false] using word_bound (n := n) (source := source) (E := E) setup checks query)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.typed_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.typed_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.raw_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.raw_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.low_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.low_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.word_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.word_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.word_program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.word_program_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.typed_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesServer.accept_zero,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesBeacon.finish_zero,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.literal_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTypedCaps.typed_step]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.word_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.observed_low_bills,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.low_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.post_zero,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTypedCaps.post_zero]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.word_program_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.word_bound]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordClient.word]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped.free includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler]
