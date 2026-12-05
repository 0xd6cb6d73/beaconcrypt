-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative
/-! Known ordinary record work forwards public hashes and the actual source writer's coins to the shared initial-material client. Native KDF and AEAD calls remain local computations. Bounds inspect the saved compiler tree, retain arbitrary fallible writer state, and do not identify original source randomness with a World effect counter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceNative
variable {P E A : Type}
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative (compile)
open AdaptiveCtxDynamicKnownBounds (HashRoute TargetClass)
open AdaptiveCtxQueryBounds (SourceSeal)
open AdaptiveCtxReceive (IsRawQuery)
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))

/-- Each actual native public hash contributes one shared hash request; all original writer coins contribute zero hashes. -/
theorem hash_query (query : RawCtxMixedOwner.NativeSpec.Domain) (before : P) :
    ((compile source reserve query).run before).IsQueryBoundP HashRoute
      (if RawCtxMixedOwner.callKind query = .hash then 1 else 0) := by
  have leaf (request : RawCtxMixedOwner.NativeSpec.Domain) :
      (PqxdhServerAuthCtxAmbient.native source (fun _ => none) request).IsQueryBoundP HashRoute
        (if RawCtxMixedOwner.callKind request = .hash then 1 else 0) := by
    have bounded : OracleComp.IsQueryBoundP (spec := RawCtxMixedOwner.NativeSpec)
        (RawCtxMixedOwner.NativeSpec.query request) (fun query => RawCtxMixedOwner.callKind query = .hash)
        (if RawCtxMixedOwner.callKind request = .hash then 1 else 0) := by
      apply (isQueryBoundP_query_iff _ _ _).2
      intro counted
      simp only [counted, ite_true, Nat.zero_lt_succ]
    simpa only [simulateQ_spec_query] using
      PqxdhServerAuthCtxAmbient.native_hash source (fun _ => none) _ _ bounded
  rcases query with request | (sealing | (opening | (bytes | frame)))
  case inr.inr.inr.inr =>
    exact (PqxdhServerAuthCtxAmbient.coin_other ((RegistrationNativePlatformOrdinaryWriter.write reserve frame).run before)).1
  all_goals
    simp only [compile, StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff]
    exact leaf _

/-- The complete adaptive known-native compiler has the same public-hash allowance as the original reached native hashes. -/
theorem hash_program (work : OracleComp RawCtxMixedOwner.NativeSpec A) (budget : Nat)
    (bounded : work.IsQueryBoundP (fun query => RawCtxMixedOwner.callKind query = .hash) budget) (before : P) :
    ((simulateQ (compile source reserve) work).run before).IsQueryBoundP HashRoute budget :=
  bounded.simulateQ_run_StateT_of_step (hash_query source reserve) before

/-- Locally computed ordinary AEAD, HKDF and actual writer operations never call the selected initial-material seal service. -/
theorem seal_query (query : RawCtxMixedOwner.NativeSpec.Domain) (before : P) :
    ((compile source reserve query).run before).IsQueryBoundP (TargetClass SourceSeal) 0 := by
  have leaf (request : RawCtxMixedOwner.NativeSpec.Domain) :
      (PqxdhServerAuthCtxAmbient.native source (fun _ => none) request).IsQueryBoundP (TargetClass SourceSeal) 0 := by
    simpa only [simulateQ_spec_query] using
      (PqxdhServerAuthCtxAmbient.native_other source (fun _ => none) (RawCtxMixedOwner.NativeSpec.query request)).1
  rcases query with request | (sealing | (opening | (bytes | frame)))
  case inr.inr.inr.inr =>
    exact (PqxdhServerAuthCtxAmbient.coin_other ((RegistrationNativePlatformOrdinaryWriter.write reserve frame).run before)).2.1
  all_goals
    simp only [compile, StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff]
    exact leaf _

/-- Locally computed ordinary openings and actual writer operations never call the selected initial-material raw-opening service. -/
theorem raw_query (query : RawCtxMixedOwner.NativeSpec.Domain) (before : P) :
    ((compile source reserve query).run before).IsQueryBoundP (TargetClass IsRawQuery) 0 := by
  have leaf (request : RawCtxMixedOwner.NativeSpec.Domain) :
      (PqxdhServerAuthCtxAmbient.native source (fun _ => none) request).IsQueryBoundP (TargetClass IsRawQuery) 0 := by
    simpa only [simulateQ_spec_query] using
      (PqxdhServerAuthCtxAmbient.native_other source (fun _ => none) (RawCtxMixedOwner.NativeSpec.query request)).2.1
  rcases query with request | (sealing | (opening | (bytes | frame)))
  case inr.inr.inr.inr =>
    exact (PqxdhServerAuthCtxAmbient.coin_other ((RegistrationNativePlatformOrdinaryWriter.write reserve frame).run before)).2.2
  all_goals
    simp only [compile, StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff]
    exact leaf _

/-- Complete arbitrary ordinary record continuations have zero selected initial-material seal or raw calls, even when their writer uses adaptive source randomness. -/
theorem private_program (work : OracleComp RawCtxMixedOwner.NativeSpec A) (before : P) :
    ((simulateQ (compile source reserve) work).run before).IsQueryBoundP (TargetClass SourceSeal) 0 ∧
      ((simulateQ (compile source reserve) work).run before).IsQueryBoundP (TargetClass IsRawQuery) 0 := by
  constructor
  · apply (isQueryBoundP_false work 0).simulateQ_run_StateT_of_step
    exact seal_query source reserve
  · apply (isQueryBoundP_false work 0).simulateQ_run_StateT_of_step
    exact raw_query source reserve

/-- The source writer's own explicit uniform-query bound is preserved one for one; it is not inferred from a protocol effect counter. -/
theorem writer_coins (frame : PqxdhDeploymentNative.Frame) (before : P) (budget : Nat)
    (bounded : ((RegistrationNativePlatformOrdinaryWriter.write reserve frame).run before).IsTotalQueryBound budget) :
    ((compile source reserve (.inr (.inr (.inr (.inr frame))))).run before).IsTotalQueryBound budget :=
  PqxdhServerAuthCtxAmbient.coin_bound _ budget bounded

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceNative.hash_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceNative.hash_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceNative.hash_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceNative.hash_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceNative.seal_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceNative.seal_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceNative.raw_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceNative.raw_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceNative.private_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceNative.private_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceNative.writer_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceNative.writer_coins
