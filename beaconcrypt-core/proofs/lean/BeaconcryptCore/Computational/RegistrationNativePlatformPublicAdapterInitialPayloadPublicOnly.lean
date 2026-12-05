-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative
/-! Literal known-native work performs local known-key computation and forwards only external coins/public hashes. It does not call selected sealing or opening. This is a source-tree bill, not a consequence inferred from output equality. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly
open AdaptiveCtxDynamicKnownKeys
variable {A P E : Type}

def IsPrivate : Spec.Domain → Prop
  | .inl (.inl (.inl _)) | .inl (.inl (.inr (.inl _))) => False
  | _ => True

instance : DecidablePred IsPrivate := fun request => by
  rcases request with ((coin | (hash | input)) | raw) | known <;> simp only [IsPrivate] <;> infer_instance

/-- Every actual external probability program forwards only its literal public uniform requests. -/
theorem coins (work : ProbComp A) :
    (simulateQ PqxdhServerAuthCtxAmbient.coin work).IsQueryBoundP IsPrivate 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ work 0 (isQueryBoundP_false _ 0)
  intro query
  simp only [PqxdhServerAuthCtxAmbient.coin, isQueryBoundP_query_iff, IsPrivate, IsEmpty.forall_iff]

/-- Literal current native source queries, including the dynamic stateful writer, contain no selected seal/raw or dynamic known-call oracle request. -/
theorem native_query
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (query : RawCtxMixedOwner.NativeSpec.Domain) (before : P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile source reserve query).run before).IsQueryBoundP IsPrivate 0 := by
  rcases query with request | (input | (input | (bytes | frame)))
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile,
      PqxdhServerAuthCtxAmbient.native, StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff,
      isQueryBoundP_pure]
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile,
      PqxdhServerAuthCtxAmbient.native, StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff,
      isQueryBoundP_pure]
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile,
      PqxdhServerAuthCtxAmbient.native, StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff,
      isQueryBoundP_pure]
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile,
      PqxdhServerAuthCtxAmbient.native, PqxdhServerAuthCtxAmbient.hash, StateT.run_lift, bind_pure_comp,
      isQueryBoundP_map_iff, isQueryBoundP_query_iff, IsPrivate, IsEmpty.forall_iff]
  · exact coins ((RegistrationNativePlatformOrdinaryWriter.write reserve frame).run before)

/-- The actual whole known-native controller retains its stateful allocator and every adaptive native result while using only shared public effects. -/
theorem native_program
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (work : OracleComp RawCtxMixedOwner.NativeSpec A) (before : P) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile source reserve) work).run before).IsQueryBoundP IsPrivate 0 := by
  apply (isQueryBoundP_false work 0).simulateQ_run_of_step
  · intro query impossible
    exact impossible.elim
  · intro query _free previous
    exact native_query source reserve query previous

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.native_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.native_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.native_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.native_program
