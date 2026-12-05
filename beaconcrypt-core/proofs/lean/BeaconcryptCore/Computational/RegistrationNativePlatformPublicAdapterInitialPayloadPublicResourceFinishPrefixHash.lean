-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerHash
import BeaconcryptCore.Computational.RegistrationNativeBeaconPreparationCosts
/-! Actual response authentication and root preparation retain their original two-hash source bill under the key-free initial Finish prefix. Removing the excluded legacy material leaf adds no hash. Stage embedding preserves each reached public hash and all adaptive failure continuations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixHash
open PqxdhRecordLiftInterface (EnvEffects effectKind)
open PqxdhServerAuthExperiment (Setup)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash (StageHash)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerHash (ServerHash)
open PqxdhRecordLiftCtxProgramBounds (Weighted)
variable {n : Nat} {ι KemSK Auxiliary A : Type} {base : OracleSpec ι}

def ReferenceHash (n : Nat) (KemSK : Type) (query : (RegistrationBeaconReferenceCompiler.Spec n KemSK).Domain) : Prop :=
  RegistrationNativeReferenceCosts.bill 0 0 query .hash = 1

instance : DecidablePred (ReferenceHash n KemSK) := fun query => by unfold ReferenceHash; infer_instance

def FinishHash (n : Nat) (KemSK : Type) : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK).Domain → Prop
  | .inl query => ReferenceHash n KemSK query.1
  | .inr query => ServerHash query

noncomputable instance : DecidablePred (FinishHash n KemSK) := Classical.decPred _

private theorem indicator (query : (RegistrationBeaconReferenceCompiler.Spec n KemSK).Domain) :
    (if ReferenceHash n KemSK query then 1 else 0) = RegistrationNativeReferenceCosts.bill 0 0 query .hash := by
  rcases query with message | ((message | (publication | effect)) | kem)
  case inr.inl.inr.inl =>
    rcases publication with raw | signing
    · simp [ReferenceHash, RegistrationNativeReferenceCosts.bill, RegistrationNativePublicationCosts.bill, RegistrationNativePublicationCosts.hashCost]
    · cases signing <;> simp [ReferenceHash, RegistrationNativeReferenceCosts.bill, RegistrationNativePublicationCosts.bill,
        RegistrationNativePublicationCosts.hashCost, RegistrationNativePrimitiveCosts.coinCost]
  case inr.inl.inr.inr =>
    by_cases hit : effectKind effect = .hash <;> simp [ReferenceHash, RegistrationNativeReferenceCosts.bill, hit]
  all_goals simp [ReferenceHash, RegistrationNativeReferenceCosts.bill, RegistrationNativePrimitiveCosts.coinCost]

private theorem weighted_iff {I : Type} {spec : OracleSpec I}
    (work : OracleComp spec A) (predicate : I → Prop) [DecidablePred predicate] (budget : Nat) :
    Weighted (fun query => if predicate query then 1 else 0) work budget ↔ work.IsQueryBoundP predicate budget := by
  unfold Weighted IsQueryBoundP
  apply isQueryBound_congr
  · intro query available
    by_cases hit : predicate query
    · simp only [hit, ite_true, not_true_eq_false, false_or]
      omega
    · simp [hit]
  · intro query available
    by_cases hit : predicate query <;> simp only [hit, ite_true, ite_false, Nat.sub_zero]

/-- Every literal original response-prefix continuation keeps its native hash count under the actual excluded-material prefix compiler. -/
theorem prefix_program (work : OracleComp (RegistrationBeaconReferenceCompiler.Spec n KemSK) A)
    (budget : Nat) (bounded : work.IsQueryBoundP (ReferenceHash n KemSK) budget) :
    (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prefixEmbedding
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.compilePrefix work)).IsQueryBoundP (FinishHash n KemSK) budget := by
  rw [← QueryImpl.simulateQ_compose]
  apply RawCtxSourceOpen.simulate_bound _ (ReferenceHash n KemSK) _ work budget bounded
  intro query
  rcases query with message | ((message | common) | kem)
  all_goals
    simp [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.compilePrefix,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prefixEmbedding,
      isQueryBoundP_query_iff, FinishHash, ReferenceHash, RegistrationNativeReferenceCosts.bill,
      RegistrationNativePrimitiveCosts.coinCost]
  all_goals intro counted; simp only [counted, ite_true, Nat.zero_lt_succ]

/-- The actual moved source authentication and agreement-preparation body has the original two-hash allowance for all response and Rust failure paths. -/
theorem prepared (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (packet : Option registration.ResponsePacket) (owner : SelectedOwner source) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prepared setup source packet).run owner).run env).IsQueryBoundP (FinishHash n KemSK) 2 := by
  apply prefix_program
  apply (weighted_iff _ (ReferenceHash n KemSK) 2).mp
  have original := RegistrationNativeBeaconPreparationCosts.preparation_bound (n := n) setup source packet owner env 0 0 .hash
  simpa [indicator, RegistrationNativeBeaconPreparationCosts.preparationBill, RegistrationNativePublicationCosts.hashCost,
    RegistrationNativePrimitiveCosts.coinCost] using original

/-- Embedding genuine initial record work preserves its public hash count exactly. -/
theorem stage (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (budget : Nat) (bounded : work.IsQueryBoundP StageHash budget) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.stage (KemSK := KemSK)) work).IsQueryBoundP (FinishHash n KemSK) budget := by
  apply RawCtxSourceOpen.simulate_bound _ StageHash _ work budget bounded
  intro query
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.stage, isQueryBoundP_query_iff,
    FinishHash, ServerHash]
  by_cases hit : StageHash query <;> simp only [hit, ite_true, ite_false, true_implies, Nat.zero_lt_succ, false_implies]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixHash.prefix_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixHash.prefix_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixHash.prepared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixHash.prepared

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixHash.stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixHash.stage
