-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing
import BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownBounds
/-! Selected-component embedding preserves exact source query categories, and actual material sealing charges selected attempts or known local hashing on every writer outcome. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf RawCtxSelectedMessageKey
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport (embed)

private theorem embed_bound {Result : Type}
    (p : ReceiveSpec.Domain → Prop) (q : AdaptiveCtxDynamicKnownKeys.Spec.Domain → Prop)
    [DecidablePred p] [DecidablePred q]
    (matching : ∀ query, q (.inl query) ↔ p query)
    (work : OracleComp ReceiveSpec Result) (cap : Nat) (bounded : work.IsQueryBoundP p cap) :
    (simulateQ embed work).IsQueryBoundP q cap := by
  apply RawCtxSourceOpen.simulate_bound embed p q work cap bounded
  intro query
  by_cases charged : p query <;> simp [embed, matching query, charged]

/-- Every target-only category keeps its exact source-program allowance after embedding. -/
theorem embed_target {Result : Type} (predicate : ReceiveSpec.Domain → Prop) [DecidablePred predicate]
    (work : OracleComp ReceiveSpec Result) (cap : Nat) (bounded : work.IsQueryBoundP predicate cap) :
    (simulateQ embed work).IsQueryBoundP (TargetClass predicate) cap :=
  embed_bound predicate _ (fun _ => Iff.rfl) work cap bounded

/-- The shared public-hash count is unchanged by selected-component embedding. -/
theorem embed_hash {Result : Type} (work : OracleComp ReceiveSpec Result) (cap : Nat)
    (bounded : work.IsQueryBoundP SourceHash cap) :
    (simulateQ embed work).IsQueryBoundP HashRoute cap :=
  embed_bound SourceHash _ (fun _ => Iff.rfl) work cap bounded

/-- Embedding inserts no random query and preserves the original explicit-coin allowance. -/
theorem embed_uniform {Result : Type} (work : OracleComp ReceiveSpec Result) (cap : Nat)
    (bounded : work.IsQueryBoundP SourceUniform cap) :
    (simulateQ embed work).IsQueryBoundP UniformRoute cap :=
  embed_bound SourceUniform _ (fun _ => Iff.rfl) work cap bounded

/-- Every valid selected attempt is counted before the optional writer reply; known material makes no selected seal query. -/
theorem call_seal_bound (crypto : Pqxdh.Crypto) (writer : RawCtxMixedShared.Writer)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext) :
    (call crypto writer input).IsQueryBoundP (TargetClass SourceSeal)
      (match input.material with | .hidden _ => 1 | .known _ => 0) := by
  unfold call
  cases input.material with
  | hidden nonce => exact embed_target _ _ _ (RawCtxSelectedMessageSealing.selected_bills writer nonce input.sequence input.context).1
  | known material =>
    rw [isQueryBoundP_map_iff]
    exact embed_target _ _ _ (RawCtxSelectedMessageSealing.known_bills crypto writer ⟨material, input.sequence, input.context⟩).2.1

/-- Known-material seals retain the actual shared commitment hash; selected sealing accounts for its private hash inside the challenger. -/
theorem call_hash_bound (crypto : Pqxdh.Crypto) (writer : RawCtxMixedShared.Writer)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext) :
    (call crypto writer input).IsQueryBoundP HashRoute
      (match input.material with | .hidden _ => 0 | .known _ => 1) := by
  unfold call
  cases input.material with
  | hidden nonce => exact embed_hash _ _ (RawCtxSelectedMessageSealing.selected_bills writer nonce input.sequence input.context).2.1
  | known material =>
    rw [isQueryBoundP_map_iff]
    exact embed_hash _ _ (RawCtxSelectedMessageSealing.known_bills crypto writer ⟨material, input.sequence, input.context⟩).1

/-- Source sealing invokes no raw verification and adds no explicit coin request. -/
theorem call_other_bounds (crypto : Pqxdh.Crypto) (writer : RawCtxMixedShared.Writer)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext) :
    (call crypto writer input).IsQueryBoundP (TargetClass IsRawQuery) 0 ∧
      (call crypto writer input).IsQueryBoundP UniformRoute 0 := by
  unfold call
  cases input.material with
  | hidden nonce =>
    exact ⟨embed_target _ _ _ (RawCtxSelectedMessageSealing.selected_bills writer nonce input.sequence input.context).2.2.1,
      embed_uniform _ _ (RawCtxSelectedMessageSealing.selected_bills writer nonce input.sequence input.context).2.2.2⟩
  | known material =>
    simp only [isQueryBoundP_map_iff]
    exact ⟨embed_target _ _ _ (RawCtxSelectedMessageSealing.known_bills crypto writer ⟨material, input.sequence, input.context⟩).2.2,
      embed_uniform _ _ (RawCtxSelectedMessageSealing.known_uniform crypto writer ⟨material, input.sequence, input.context⟩)⟩

#guard_full_output_values call_seal_bound includes [RawCtxSelectedMessageSealing.selected_bills, RawCtxSelectedMessageSealing.known_bills]
#guard_full_output_values call_hash_bound includes [RawCtxSelectedMessageSealing.selected_bills, RawCtxSelectedMessageSealing.known_bills]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.embed_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.embed_target

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.embed_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.embed_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.embed_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.embed_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call_seal_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call_seal_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call_hash_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call_hash_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call_other_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call_other_bounds
