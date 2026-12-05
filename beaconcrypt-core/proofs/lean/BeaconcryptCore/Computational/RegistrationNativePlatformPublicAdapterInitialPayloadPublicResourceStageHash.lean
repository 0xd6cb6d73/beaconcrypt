-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashRoute
import BeaconcryptCore.Computational.RegistrationNativePlatformNativeFrontendBills
/-! The actual initial Stage compiler transports reached native public hashes into the same component surface. Known and offselected branches retain their literal record, signing, writer and installation continuations; their shared hash bill follows the original source operation bounds. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash
open BeaconcryptCore.Refinement
open PqxdhRecordLiftInterface (EnvEffects effectKind)
open AdaptiveCtxDynamicKnownBounds (HashRoute)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld (EffectWork)
open RegistrationNativePlatformBoundCompiler (PublicState)
open PqxdhRecordLiftCtxProgramBounds (Weighted)
variable {n : Nat} {P E S A : Type}

def StageHash : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain → Prop
  | .inl effect => EffectWork effect
  | .inr query => HashRoute query

noncomputable instance : DecidablePred (StageHash (n := n)) := Classical.decPred _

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

/-- Every source effect leaf forwards its genuine public hash once and adds no hash for external probability or administrative work. -/
theorem effects (query : (RegistrationNativePlatformEffectCompiler.Spec n).Domain) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects query).IsQueryBoundP StageHash
      (RegistrationNativePlatformNativeBuildBills.effectCost .hash query) := by
  rcases query with (coin | capability) | coin
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
      isQueryBoundP_query_iff, StageHash, EffectWork,
      RegistrationNativePlatformNativeBuildBills.effectCost, effectKind, false_implies]
  · cases capability <;>
      simp [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
        PqxdhServerAuthCtxAmbient.hash, RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
        isQueryBoundP_query_iff, StageHash, EffectWork,
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.CapabilityWork,
        RegistrationNativePlatformNativeBuildBills.effectCost, effectKind, HashRoute, AdaptiveCtxQueryBounds.SourceHash]
  · simp [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
      PqxdhServerAuthCtxAmbient.coin, RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
      isQueryBoundP_query_iff, StageHash, RegistrationNativePlatformNativeBuildBills.effectCost,
      HashRoute, AdaptiveCtxQueryBounds.SourceHash]

/-- Adaptive original source continuations retain their proved hash bill under the actual Stage lowering. -/
theorem lower (work : StateT S (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) A)
    (before : S) (budget : Nat)
    (bounded : Weighted (RegistrationNativePlatformNativeBuildBills.effectCost .hash) (work.run before) budget) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower work).run before).IsQueryBoundP StageHash budget := by
  apply (weighted_iff _ StageHash budget).mp
  apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate
    (RegistrationNativePlatformNativeBuildBills.effectCost .hash) _ _ (work.run before) budget bounded
  intro query
  exact (weighted_iff _ StageHash _).mpr (effects query)

/-- The genuine Stage World embedding preserves the original environment hash bill on every adaptive continuation. -/
theorem environment (work : OracleComp (EnvEffects n) A) (budget : Nat)
    (bounded : Weighted (RegistrationNativeBuildCosts.envCost .hash) work budget) :
    (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world work).IsQueryBoundP StageHash budget := by
  apply (weighted_iff _ StageHash budget).mp
  apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate
    (RegistrationNativeBuildCosts.envCost .hash) _ _ work budget bounded
  intro query
  have boundedQuery := RegistrationNativeWeightedContext.query_bound
    (fun q => if StageHash q then 1 else 0) (.inl query)
  rcases query with coin | capability
  · simpa [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world,
      RegistrationNativeBuildCosts.envCost, effectKind, StageHash, EffectWork, ite_false] using boundedQuery
  · cases capability <;>
      simpa [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world,
        RegistrationNativeBuildCosts.envCost, effectKind, StageHash, EffectWork,
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.CapabilityWork] using boundedQuery

variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (qSign : Nat) (signing : ∀ request, (sign request).IsTotalQueryBound qSign)

include signing

/-- The complete actual known-output branch has at most four reached public hash leaves, for every source result and persistent platform history. -/
theorem known (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (output : PqxdhServerAuthKeySchedule.Output) (before : PublicState P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.known (n := n) source view failure allocation erased helper sign writer
      control initial output).run before).IsQueryBoundP StageHash 4 := by
  apply lower
  simpa [RegistrationNativePlatformNativeFrontendBills.branchCost,
    RegistrationNativePlatformNativeFrontendBills.publicationCost, RegistrationNativePublicationCosts.hashCost,
    RegistrationNativePrimitiveCosts.coinCost, RegistrationNativeBuildCosts.adminCost] using
    RegistrationNativePlatformNativeFrontendBills.branch_bound source view failure allocation helper writer sign qSign signing erased
      .hash control initial (.known output) before

/-- The nonselected hidden branch has the same source-derived bill without filtering its nonce or replacing its fallible native work. -/
theorem other (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n)
    (key : CtxRomAuth.CtxKey) (before : PublicState P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.other source view failure allocation erased helper sign writer
      control initial reference key).run before).IsQueryBoundP StageHash 4 := by
  apply lower
  simpa [RegistrationNativePlatformNativeFrontendBills.branchCost,
    RegistrationNativePlatformNativeFrontendBills.publicationCost, RegistrationNativePublicationCosts.hashCost,
    RegistrationNativePrimitiveCosts.coinCost, RegistrationNativeBuildCosts.adminCost] using
    RegistrationNativePlatformNativeFrontendBills.branch_bound source view failure allocation helper writer sign qSign signing erased
      .hash control initial (.hidden ⟨reference.slot, (key, reference.nonce)⟩) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash.effects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash.effects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash.lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash.lower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash.known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash.known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash.other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash.other

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash.environment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash.environment
