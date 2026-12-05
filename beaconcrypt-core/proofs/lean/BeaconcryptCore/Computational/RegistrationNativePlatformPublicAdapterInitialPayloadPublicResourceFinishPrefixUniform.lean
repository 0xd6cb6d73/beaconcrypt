-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish
import BeaconcryptCore.Computational.RegistrationNativeBeaconPreparationCosts
/-! The literal response authentication and agreement preparation retain their original primitive sampler allowance. The actual excluded-material prefix and the following saved Stage share one weighted source uniform ledger; no whole-controller or successful-prefix law is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixUniform
open PqxdhServerAuthExperiment (Setup)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_add)
variable {n : Nat} {ι KemSK Auxiliary A : Type} {base : OracleSpec ι}

noncomputable def referenceBill (qSign qKem : Nat) (query : (RegistrationBeaconReferenceCompiler.Spec n KemSK).Domain) : Nat :=
  RegistrationNativeReferenceCosts.bill qSign qKem query .coin +
    64 * RegistrationNativeReferenceCosts.bill qSign qKem query .administrative

noncomputable def bill (qSign qKem : Nat) : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK).Domain → Nat
  | .inl query => referenceBill qSign qKem query.1
  | .inr query => RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform.bill query

/-- Literal original prefix compilation preserves every reached source coin/administration leaf and its adaptive continuation. -/
theorem prefix_program (qSign qKem : Nat) (work : OracleComp (RegistrationBeaconReferenceCompiler.Spec n KemSK) A)
    (cap : Nat) (bounded : Weighted (referenceBill qSign qKem) work cap) :
    Weighted (bill qSign qKem)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prefixEmbedding
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.compilePrefix work)) cap := by
  rw [← QueryImpl.simulateQ_compose]
  apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate _ _ _ work cap bounded
  intro query
  rcases query with message | ((message | common) | kem)
  all_goals simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.compilePrefix,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prefixEmbedding, simulateQ_pure, simulateQ_spec_query]
  case inr.inl.inl => trivial
  all_goals exact RegistrationNativeWeightedContext.query_bound _ _


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixUniform.prefix_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixUniform.prefix_program
