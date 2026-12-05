-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixUniform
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
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPreparedUniform
open PqxdhServerAuthExperiment (Setup)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_add)
variable {n : Nat} {ι KemSK Auxiliary A : Type} {base : OracleSpec ι}

open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixUniform (bill referenceBill prefix_program)

private theorem reference_budget (qSign qKem : Nat)
    (work : OracleComp (RegistrationBeaconReferenceCompiler.Spec n KemSK) A) (qCoins qAdmin : Nat)
    (coins : Weighted (fun query => RegistrationNativeReferenceCosts.bill (n := n) (KemSK := KemSK) qSign qKem query .coin) work qCoins)
    (admin : Weighted (fun query => RegistrationNativeReferenceCosts.bill (n := n) (KemSK := KemSK) qSign qKem query .administrative) work qAdmin) :
    Weighted (referenceBill (n := n) (KemSK := KemSK) qSign qKem) work (qCoins + 64 * qAdmin) := by
  change Weighted (fun query => RegistrationNativeReferenceCosts.bill (n := n) (KemSK := KemSK) qSign qKem query .coin +
    64 * RegistrationNativeReferenceCosts.bill (n := n) (KemSK := KemSK) qSign qKem query .administrative) work _
  exact weighted_add _ _ work _ _ coins
    (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.scale 64 _ work _ admin)

/-- The actual complete moved authentication/agreement preparation has its original twelve primitive sampler calls on every response and Rust branch. -/
theorem prepared (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source) (qSign qKem : Nat)
    (packet : Option registration.ResponsePacket) (owner : SelectedOwner source) (env : EnvState Auxiliary) :
    Weighted (bill (n := n) (KemSK := KemSK) qSign qKem)
      (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prepared (n := n) setup source packet).run owner).run env) (12 * qKem) := by
  apply prefix_program
  have bounded := reference_budget qSign qKem _ _ _
    (RegistrationNativeBeaconPreparationCosts.preparation_bound (n := n) setup source packet owner env qSign qKem .coin)
    (RegistrationNativeBeaconPreparationCosts.preparation_bound (n := n) setup source packet owner env qSign qKem .administrative)
  have cap : RegistrationNativeBeaconPreparationCosts.preparationBill qKem .coin +
      64 * RegistrationNativeBeaconPreparationCosts.preparationBill qKem .administrative = 12 * qKem := by
    simp [RegistrationNativeBeaconPreparationCosts.preparationBill, RegistrationNativePublicationCosts.hashCost,
      RegistrationNativePrimitiveCosts.coinCost, Nat.mul_comm]
  rw [cap] at bounded
  exact bounded

/-- Actual initial opening/installation Stage embedding retains the same source uniform cost. -/
theorem stage (qSign qKem : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (cap : Nat) (bounded : Weighted RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.bill work cap) :
    Weighted (bill (n := n) (KemSK := KemSK) qSign qKem)
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.stage (n := n) (KemSK := KemSK)) work) cap := by
  apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate _ _ _ work cap bounded
  intro query
  exact RegistrationNativeWeightedContext.query_bound (source := RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK)
    (bill qSign qKem) (.inr (.inr query))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPreparedUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPreparedUniform.prepared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPreparedUniform.prepared

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPreparedUniform.stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPreparedUniform.stage
