-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
/-! Selected initial seals and openings have separate actual compiler bills. Routing another reference performs known-key work rather than consuming a selected-key call; its hashing is retained by the shared component and must be charged separately. The final source callback ledger is not replaced by these local bounds. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider (route compile)
variable {P E A : Type}

private theorem route_step (selected reference : Nat) (knownKeys : Nat → CtxKey)
    (category : ReceiveSpec.Domain → Prop) [DecidablePred category]
    (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) :
    (route selected reference knownKeys query).IsQueryBoundP (TargetClass category)
      (if TargetClass category query then 1 else 0) := by
  cases query with
  | inl request =>
    by_cases same : reference = selected
    · simp only [route, ite_eq_left same]
      rw [isQueryBoundP_query_iff]
      intro hit
      simp only [hit, ite_true]
      decide
    · simp only [route, ite_eq_right same]
      rw [isQueryBoundP_query_iff]
      simp only [TargetClass, false_implies]
  | inr known =>
    simp only [route, TargetClass, ite_false]
    rw [isQueryBoundP_query_iff]
    simp only [TargetClass, false_implies]

/-- Routing never increases the selected-call allowance, including known keys that alias selected bytes. -/
theorem route_bound (selected reference : Nat) (knownKeys : Nat → CtxKey)
    (category : ReceiveSpec.Domain → Prop) [DecidablePred category]
    (work : OracleComp AdaptiveCtxDynamicKnownKeys.Spec A) (bound : Nat)
    (bounded : work.IsQueryBoundP (TargetClass category) bound) :
    (simulateQ (route selected reference knownKeys) work).IsQueryBoundP (TargetClass category) bound := by
  apply bounded.simulateQ_of_step
  · intro query hit
    simpa only [hit, ite_true] using route_step selected reference knownKeys category query
  · intro query absent
    simpa only [absent, ite_false] using route_step selected reference knownKeys category query

/-- An actual initial Build attempts at most one selected seal, separately from every ordinary send count. -/
theorem seal_bound (selected reference : Nat) (knownKeys : Nat → CtxKey)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : P) :
    (((compile selected knownKeys allocation writer) (.inl (.seal reference initial placeholder nonce seed))).run before).IsQueryBoundP
      (TargetClass AdaptiveCtxQueryBounds.SourceSeal) 1 :=
  route_bound selected reference knownKeys _ _ _
    (RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record_seal_bound allocation writer initial placeholder nonce seed before)

/-- No actual initial Build is an opening query, including its fallible prefix allocation and writer branches. -/
theorem seal_raw_bound (selected reference : Nat) (knownKeys : Nat → CtxKey)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : P) :
    (((compile selected knownKeys allocation writer) (.inl (.seal reference initial placeholder nonce seed))).run before).IsQueryBoundP
      (TargetClass IsRawQuery) 0 :=
  route_bound selected reference knownKeys _ _ _
    (RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record_raw_bound allocation writer initial placeholder nonce seed before)

/-- Every initial Finish attempts at most one selected opening under its actual parsed frame. -/
theorem open_bound (selected reference : Nat) (knownKeys : Nat → CtxKey)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : P) :
    (((compile selected knownKeys allocation writer) (.inl (.openRecord reference descriptor nonce seed))).run before).IsQueryBoundP
      (TargetClass IsRawQuery) 1 := by
  simp only [compile, StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff]
  exact route_bound selected reference knownKeys IsRawQuery _ _
    (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client_raw_bound descriptor nonce seed)

/-- Initial Finish never consumes a selected seal slot. -/
theorem open_seal_bound (selected reference : Nat) (knownKeys : Nat → CtxKey)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : P) :
    (((compile selected knownKeys allocation writer) (.inl (.openRecord reference descriptor nonce seed))).run before).IsQueryBoundP
      (TargetClass AdaptiveCtxQueryBounds.SourceSeal) 0 := by
  simp only [compile, StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff]
  exact route_bound selected reference knownKeys AdaptiveCtxQueryBounds.SourceSeal _ _
    (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client_seal_bound descriptor nonce seed)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderBounds.route_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderBounds.route_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderBounds.seal_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderBounds.seal_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderBounds.seal_raw_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderBounds.seal_raw_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderBounds.open_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderBounds.open_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderBounds.open_seal_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderBounds.open_seal_bound
