-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSource
/-! Private indexed creation/reveal bills are preserved by honest-root/public-HMAC reification and ordinary-KEM reassociation. Root queries and all pool-free callbacks have zero bill for these private capabilities, independently of their replies. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootCapabilities
open RegistrationNativeKemBeaconFootprint (Kind)
variable {n : Nat} {KemSK E Value : Type} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

def predicate (kind : Kind) : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inl query => RegistrationNativePlatformPublicAdapterArchivalKemCaps.predicate (KemSK := KemSK) kind query
  | .inr _ => False
instance (kind : Kind) : DecidablePred (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) := fun query => by
  cases query <;> unfold predicate <;> infer_instance

/-- Reifying an unchanged ordinary KEM program preserves its exact private capability allowance. -/
theorem embed_bound (kind : Kind)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootServer.Old (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (cap : Nat) (bounded : work.IsQueryBoundP (RegistrationNativePlatformPublicAdapterArchivalKemCaps.predicate (KemSK := KemSK) kind) cap) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed work).IsQueryBoundP (predicate (KemSK := KemSK) kind) cap := by
  apply RawCtxSourceOpen.simulate_bound _ _ _ _ cap bounded
  intro query
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, predicate, isQueryBoundP_query_iff]
  intro counted
  simp only [ite_eq_left counted]
  decide

/-- The original local Server/Beacon compiler embedding preserves private creation/reveal allowances. -/
theorem old_bound (kind : Kind)
    (work : OracleComp (RegistrationNativeKemServerInterface.Spec n source KemSK) Value) (cap : Nat)
    (bounded : work.IsQueryBoundP (RegistrationNativeKemCompilerFootprint.predicate
      (RegistrationNativeKemServerInterface.Ambient n source) KemSK kind) cap) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemInterface.old (E := E)) work)).IsQueryBoundP (predicate (KemSK := KemSK) kind) cap :=
  embed_bound kind _ cap (RegistrationNativePlatformPublicAdapterArchivalKemCaps.old_bound kind work cap bounded)

/-- Actual local reads add no indexed private capability to the complete archival client. -/
theorem get_zero (kind : Kind) :
    (RegistrationNativePlatformPublicAdapterArchivalRootClient.get (n := n) (source := source) (E := E) (KemSK := KemSK)).IsQueryBoundP (predicate (KemSK := KemSK) kind) 0 := by
  apply old_bound kind _ 0
  simp [RegistrationNativeKemServerInterface.get, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]

/-- Local native state updates add no indexed private capability. -/
theorem modify_zero (kind : Kind)
    (change : RegistrationNativeKemServerState.State n source → RegistrationNativeKemServerState.State n source) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemInterface.old (E := E))
        (RegistrationNativeKemServerInterface.modify (KemSK := KemSK) change))).IsQueryBoundP (predicate (KemSK := KemSK) kind) 0 := by
  apply old_bound kind _ 0
  unfold RegistrationNativeKemServerInterface.modify
  apply isQueryBoundP_bind (m := 0)
  · simp [RegistrationNativeKemServerInterface.get, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]
  · intro before _
    simp [RegistrationNativeKemServerInterface.put, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]

/-- Every actual pool-free current callback is quiet for the private indexed capability classes. -/
theorem current_zero (kind : Kind) (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalRootServer.current (n := n) (source := source) (KemSK := KemSK) query).IsQueryBoundP
      (predicate (KemSK := KemSK) kind) 0 :=
  embed_bound kind _ 0 (RegistrationNativePlatformPublicAdapterArchivalKemCaps.current_zero kind query)

/-- Reassociation into the ordinary KEM interface preserves the same creation/reveal allowance, for every primitive reply. -/
theorem reassociate_bound (kind : Kind)
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (cap : Nat) (bounded : work.IsQueryBoundP (predicate (KemSK := KemSK) kind) cap) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile work).IsQueryBoundP
      (RegistrationNativeKemCompilerFootprint.predicate
        (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.Ambient (n := n) (source := source) (E := E)) KemSK kind) cap := by
  apply RawCtxSourceOpen.simulate_bound _ _ _ _ cap bounded
  intro query
  rcases query with (query | (query | key)) | query
  · simp [RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile, predicate,
      RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]
  · cases query <;> cases kind <;> simp [RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile, predicate,
      RegistrationNativePlatformPublicAdapterArchivalKemCaps.predicate, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]
  · simp [RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile, predicate,
      RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]
  · simp [RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile, predicate,
      RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootCapabilities

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.embed_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.embed_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.old_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.old_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.get_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.get_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.modify_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.modify_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.current_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.current_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.reassociate_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.reassociate_bound
