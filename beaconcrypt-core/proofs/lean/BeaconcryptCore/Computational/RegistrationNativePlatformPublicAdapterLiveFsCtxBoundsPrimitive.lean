-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSealing
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotOpening

/-! Literal resource classes commute with the actual known-history compiler and directional-cell interpretation. Every selected/known seal and raw opening keeps its original request; costs are charged before any optional reply or nonce refusal. These local syntax bounds do not assume a body budget, freshness, source correspondence or successful result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RawCtxSelectedMessageKey (Slot)

/-- The three actual resource counters consumed by the unchanged CTX losses. -/
inductive QueryClass where
  | hash | seal | raw

/-- Exact predicates on the final dynamic selected/known CTX interface. -/
def classPredicate : QueryClass → AdaptiveCtxDynamicKnownKeys.Spec.Domain → Prop
  | .hash => HashRoute
  | .seal => TargetClass SourceSeal
  | .raw => TargetClass IsRawQuery

instance classPredicateDecidable (kind : QueryClass) : DecidablePred (classPredicate kind) := by
  cases kind <;> dsimp only [classPredicate] <;> infer_instance

private def indexedQuery (next : Nat) : Known.Spec.Domain → AdaptiveCtxDynamicKnownKeys.Spec.Domain
  | .inl selected => .inl selected
  | .inr known => .inr ⟨next, known.key, known.decode, known.request⟩

/-- Resource categories before the compiler assigns a private known-history index. -/
def knownPredicate (kind : QueryClass) (query : Known.Spec.Domain) : Prop :=
  classPredicate kind (indexedQuery 0 query)

instance knownPredicateDecidable (kind : QueryClass) : DecidablePred (knownPredicate kind) :=
  fun query => inferInstanceAs (Decidable (classPredicate kind (indexedQuery 0 query)))

/-- Cell requests have no CTX resource cost; only literal CTX requests carry these predicates. -/
def servicePredicate (kind : QueryClass) : ServiceSpec.Domain → Prop
  | .inl _ => False
  | .inr query => knownPredicate kind query

instance servicePredicateDecidable (kind : QueryClass) : DecidablePred (servicePredicate kind) := fun query => by
  cases query <;> dsimp only [servicePredicate] <;> infer_instance

private theorem compiler_step (kind : QueryClass) (query : Known.Spec.Domain) (next : Nat) :
    ((Known.compiler query).run next).IsQueryBoundP (classPredicate kind)
      (if knownPredicate kind query then 1 else 0) := by
  cases kind <;> cases query <;>
    simp only [Known.compiler, StateT.run, bind_pure_comp, isQueryBoundP_map_iff]
  all_goals apply (isQueryBoundP_query_iff _ _ _).mpr
  all_goals intro counted
  all_goals simp_all [knownPredicate, indexedQuery, classPredicate, HashRoute, TargetClass]

/-- Every full compiler run preserves its exact hash, selected-seal or selected-raw allowance at every entering private index. -/
theorem compiler_class_bound {A : Type} (kind : QueryClass) (work : OracleComp Known.Spec A)
    (bound : Nat) (bounded : work.IsQueryBoundP (knownPredicate kind) bound) (next : Nat) :
    ((simulateQ Known.compiler work).run next).IsQueryBoundP (classPredicate kind) bound :=
  bounded.simulateQ_run_StateT_of_step (compiler_step kind) next

/-- Original probabilistic work is forwarded through the ambient coin branch and contributes none of the three CTX resources. -/
theorem coins_known_bound {A : Type} (kind : QueryClass) (work : ProbComp A) :
    (simulateQ Known.coin work).IsQueryBoundP (knownPredicate kind) 0 := by
  apply RawCtxSourceOpen.simulate_bound Known.coin (fun _ => False) (knownPredicate kind) work 0
    (isQueryBoundP_false _ 0)
  intro query
  cases kind <;> simp [Known.coin, knownPredicate, indexedQuery, classPredicate, HashRoute,
    TargetClass, SourceHash, SourceSeal, IsRawQuery]

/-- Fixed-world interpretation evaluates cells using only their original coins; literal CTX classes keep their complete adaptive bound. -/
theorem evaluate_class_bound {A : Type} (kind : QueryClass)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (depth : Nat)
    (work : OracleComp ServiceSpec A) (bound : Nat)
    (bounded : work.IsQueryBoundP (servicePredicate kind) bound) :
    (simulateQ (evaluateCells crypto world stop direction depth) work).IsQueryBoundP (knownPredicate kind) bound := by
  apply RawCtxSourceOpen.simulate_bound (evaluateCells crypto world stop direction depth)
    (servicePredicate kind) (knownPredicate kind) work bound bounded
  intro query
  cases query with
  | inl cell =>
    change (simulateQ Known.coin (implementation crypto world stop direction depth cell)).IsQueryBoundP
      (knownPredicate kind) 0
    exact coins_known_bound kind _
  | inr query =>
    change OracleComp.IsQueryBoundP (Known.Spec.query query : OracleComp Known.Spec (Known.Spec.Range query))
      (knownPredicate kind)
      (if knownPredicate kind query then 1 else 0)
    apply (isQueryBoundP_query_iff _ _ _).mpr
    intro counted
    simp [counted]

/-- Selected seals cost one selected attempt; known seals cost one shared hash, even if their key bytes alias the selected key. -/
def sealingCost : QueryClass → Slot → Nat
  | .hash, .known _ => 1
  | .seal, .hidden _ => 1
  | _, _ => 0

/-- The complete literal typed material seal retains these costs on every optional reply and at every private history index. -/
theorem sealing_class_bound (kind : QueryClass) (decode : RawDecoder) (material : Slot)
    (context : CtxRecordContext) (plaintext : List UInt8) (next : Nat) :
    ((simulateQ Known.compiler (Material.sealingCall decode material context plaintext)).run next).IsQueryBoundP
      (classPredicate kind) (sealingCost kind material) := by
  apply compiler_class_bound
  cases kind <;> cases material <;>
    simp [Material.sealingCall, Known.sealCall, knownPredicate, indexedQuery, classPredicate, sealingCost,
      HashRoute, TargetClass, SourceSeal, SourceHash, IsRawQuery, AdaptiveCtxSharedReplayBounds.ModeHash,
      SourceWork]

/-- An admitted known opening can hash; an admitted selected opening can make one raw call. Neither seals. -/
def openingCost : QueryClass → Nat
  | .hash => 1
  | .seal => 0
  | .raw => 1

/-- Malformed frame/AD branches reject before any component query; admitted raw requests have the same bounded classes for both material constructors. -/
theorem opening_class_bound (kind : QueryClass)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) (next : Nat) :
    ((simulateQ Known.compiler (Material.openingCall input)).run next).IsQueryBoundP
      (classPredicate kind) (openingCost kind) := by
  apply compiler_class_bound
  unfold Material.openingCall
  split
  · trivial
  · split
    · cases kind <;> cases input.material <;>
        simp [knownPredicate, indexedQuery, classPredicate, openingCost,
          HashRoute, TargetClass, SourceSeal, SourceHash, IsRawQuery, AdaptiveCtxSharedReplayBounds.ModeHash,
          SourceWork]
    · trivial

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.QueryClass' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.QueryClass

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.classPredicate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.classPredicate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.knownPredicate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.knownPredicate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.servicePredicate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.servicePredicate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiler_class_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiler_class_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.coins_known_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.coins_known_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.evaluate_class_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.evaluate_class_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sealingCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sealingCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sealing_class_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sealing_class_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.openingCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.openingCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.opening_class_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.opening_class_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiler_class_bound includes [
  OracleComp.IsQueryBoundP.simulateQ_run_StateT_of_step]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.evaluate_class_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.coins_known_bound,
  BeaconcryptCore.Computational.RawCtxSourceOpen.simulate_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sealing_class_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiler_class_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.opening_class_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiler_class_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.classPredicateDecidable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.classPredicateDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.knownPredicateDecidable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.knownPredicateDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.servicePredicateDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.servicePredicateDecidable
