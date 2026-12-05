-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicExternalFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformNativeFrontendBills
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler
/-! The actual Stage lowering combines original native coin bills, conservative persistent seed allowances and individual source reservations. Known and nonselected branches retain the literal fallible record, publication and installation source with full platform state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform
open BeaconcryptCore.Refinement
open PqxdhRecordLiftInterface (EnvEffects effectKind)
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_add weighted_indicator)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform (effectBill)
open RegistrationNativePlatformBoundCompiler (PublicState)
open AdaptiveCtxDynamicKnownBounds (UniformRoute)
variable {n : Nat} {P E S A : Type}

noncomputable def bill : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain → Nat
  | .inl effect => effectBill effect
  | .inr query => if UniformRoute query then 1 else 0

noncomputable def sourceBill (query : (RegistrationNativePlatformEffectCompiler.Spec n).Domain) : Nat :=
  RegistrationNativePlatformNativeBuildBills.effectCost .coin query +
    64 * RegistrationNativePlatformNativeBuildBills.effectCost .administrative query +
      if RegistrationNativePlatformPublicExternalBuild.IsExternal query then 1 else 0

/-- Actual source effects preserve their genuine coin and administrative seed costs; public hashing adds no uniform query. -/
theorem effects (query : (RegistrationNativePlatformEffectCompiler.Spec n).Domain) :
    Weighted bill (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects query) (sourceBill query) := by
  rcases query with (coin | capability) | coin
  · simpa [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
      RegistrationNativePlatformNativeBuildBills.effectCost, sourceBill,
      RegistrationNativePlatformPublicExternalBuild.IsExternal, effectBill, effectKind, bill] using
      RegistrationNativeWeightedContext.query_bound (source := RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) bill (.inl (.inl coin))
  · cases capability <;> simp [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
      PqxdhServerAuthCtxAmbient.hash, RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
      RegistrationNativePlatformNativeBuildBills.effectCost, sourceBill,
      RegistrationNativePlatformPublicExternalBuild.IsExternal, effectBill, effectKind, bill,
      UniformRoute, AdaptiveCtxQueryBounds.SourceUniform, Weighted]
  · simp [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
      PqxdhServerAuthCtxAmbient.coin, RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
      RegistrationNativePlatformNativeBuildBills.effectCost, sourceBill,
      RegistrationNativePlatformPublicExternalBuild.IsExternal, bill,
      UniformRoute, AdaptiveCtxQueryBounds.SourceUniform, Weighted]

/-- The original independent native and external source bills combine over every actual adaptive continuation. -/
theorem source_budget (work : OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) A)
    (qCoins qAdmin qExternal : Nat)
    (coins : Weighted (RegistrationNativePlatformNativeBuildBills.effectCost .coin) work qCoins)
    (admin : Weighted (RegistrationNativePlatformNativeBuildBills.effectCost .administrative) work qAdmin)
    (external : work.IsQueryBoundP RegistrationNativePlatformPublicExternalBuild.IsExternal qExternal) :
    Weighted sourceBill work (qCoins + 64 * qAdmin + qExternal) := by
  have combined := weighted_add _ _ work _ _ coins
    (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.scale 64 _ work qAdmin admin)
  convert weighted_add _ _ work _ _ combined (weighted_indicator _ 1 work qExternal external) using 1
  · funext query; rfl
  · simp only [Nat.one_mul]

/-- Complete literal source lowering retains its weighted public uniform allowance and all native outcomes. -/
theorem lower (work : StateT S (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) A)
    (before : S) (cap : Nat) (bounded : Weighted sourceBill (work.run before) cap) :
    Weighted bill ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower work).run before) cap := by
  exact PqxdhRecordLiftCtxProgramBounds.weighted_simulate sourceBill bill _ (work.run before) cap bounded effects

/-- Actual World capabilities enter the same weighted Stage coin/seed ledger. -/
theorem environment (work : OracleComp (EnvEffects n) A) (cap : Nat) (bounded : Weighted effectBill work cap) :
    Weighted bill (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world work) cap := by
  apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate effectBill bill _ work cap bounded
  intro query
  exact RegistrationNativeWeightedContext.query_bound (source := RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) bill (.inl query)

variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (reserveBytes : Nat → StateT P ProbComp (core.result.Result Unit E))
    (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E))
    (erased : commitment.CommitmentTranscript)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (qSign byteCap packetCap : Nat)
    (signing : ∀ request, (sign request).IsTotalQueryBound qSign)
    (bytesBound : ∀ amount before, ((reserveBytes amount).run before).IsTotalQueryBound byteCap)
    (packetsBound : ∀ amount before, ((reservePackets amount).run before).IsTotalQueryBound packetCap)
local notation "allocation" => RegistrationNativePlatformConcreteSource.rawAllocation reserveBytes
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveBytes
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
include signing bytesBound packetsBound

/-- Every actual known or nonselected source branch retains its original signing and concrete capacity bills, with no nonce filtering. -/
theorem source_branch (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (choice : RegistrationNativePairedChoice.Choice n) (before : PublicState P) :
    Weighted bill
      ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
        (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer control initial choice)).run before)
      (3 * qSign + 64 + (4 * byteCap + 3 * packetCap)) := by
  apply lower
  have coins := RegistrationNativePlatformNativeFrontendBills.branch_bound source view failure allocation helper writer sign qSign signing erased .coin control initial choice before
  have admin := RegistrationNativePlatformNativeFrontendBills.branch_bound source view failure allocation helper writer sign qSign signing erased .administrative control initial choice before
  have external := RegistrationNativePlatformPublicExternalFrontend.branch_bound source view failure reserveBytes reservePackets byteCap packetCap bytesBound packetsBound sign erased control initial choice before
  simpa [RegistrationNativePlatformNativeFrontendBills.branchCost, RegistrationNativePlatformNativeFrontendBills.publicationCost,
    RegistrationNativePublicationCosts.hashCost, RegistrationNativePrimitiveCosts.coinCost,
    RegistrationNativeBuildCosts.adminCost, Nat.mul_comm] using source_budget _ _ _ _ coins admin external

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.effects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.effects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.source_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.source_budget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.lower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.environment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.environment

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.source_branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.source_branch
