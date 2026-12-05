-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand
/-! The actual offselected eager demand cache samples its full 108-byte key-schedule output, distinct from selected initial material and later two-chain World seeds. Repeated cached demands draw nothing; failed preparation, selected-slot reuse/overflow and outside inputs retain all original branches. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceKnown
open PqxdhRecordLiftInterface (EnvEffects Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand (State)
variable {n : Nat} {A : Type}
attribute [local irreducible] PqxdhServerAuthKeySchedule.fromRoot

/-- The actual complete nonselected key-schedule output has 76 plus 32 uniform bytes. -/
theorem output : ($ᵗ PqxdhServerAuthKeySchedule.Output).IsTotalQueryBound 108 := by
  change ($ᵗ (PqxdhFullSecretInputKdf.FullOutput × PqxdhSecretInputKdf.RootOutput)).IsTotalQueryBound 108
  rw [SampleableType.uniformSample_prod_eq_bind]
  exact isTotalQueryBound_bind (n₁ := 76) (n₂ := 32) (CtxComputationalSecurity.uniformFixedBytes_isTotalQueryBound 76)
    (fun _ => by
      simpa only [bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using
        CtxComputationalSecurity.uniformFixedBytes_isTotalQueryBound 32)

/-- Every original probability query is forwarded once through the existing hidden-service coin embedding. -/
theorem coins (work : ProbComp A) (budget : Nat) (bounded : work.IsTotalQueryBound budget) :
    (simulateQ (RegistrationNativeHiddenService.coins (n := n)) work).IsTotalQueryBound budget := by
  apply (isQueryBoundP_true_iff _ _).mp
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => True) (fun _ => True) work budget
    ((isQueryBoundP_true_iff _ _).mpr bounded)
  intro query
  simp only [RegistrationNativeHiddenService.coins, isQueryBoundP_query_iff]
  simp

/-- Actual offselected cache reads cost zero on a hit and at most 108 byte queries on a miss, retaining their full persistent output. -/
theorem known (bytes : Pqxdh.Bytes) (before : State n) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.known bytes).run before).IsTotalQueryBound 108 := by
  cases cached : before.known bytes with
  | some value =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.known, StateT.run, cached]
    trivial
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.known, StateT.run, cached,
      IsTotalQueryBound, isQueryBound_map_iff]
    exact coins _ 108 output

/-- Every literal demand attempt has the conservative full nonselected-cache allowance, including all selected and rejected branches. -/
theorem demand (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (input : RegistrationNativeRelatedFamily.Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (nonces : Slot n → CtxRomAuth.CtxNonce)
    (message : RegistrationNativeRelatedFamily.Message) (before : State n) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.demand source input inside candidate nonces message).run before).IsTotalQueryBound 108 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.demand
  dsimp only [StateT.run]
  split_ifs
  · cases realized : input message with
    | none => trivial
    | some bytes =>
      dsimp only
      split_ifs
      · exact (isQueryBound_map_iff _ _ _ _ _).mpr (known bytes _)
      · trivial
      · trivial
  · trivial

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceKnown.output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceKnown.output

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceKnown.coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceKnown.coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceKnown.known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceKnown.known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceKnown.demand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceKnown.demand
