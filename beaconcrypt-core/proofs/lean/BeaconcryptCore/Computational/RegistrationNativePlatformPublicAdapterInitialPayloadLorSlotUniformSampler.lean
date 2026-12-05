-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables
import BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformSamplerBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformKem
/-! Literal sampler costs of the actual initial-payload slot client. The two separate key and nonce tables are charged from their vector programs, and the challenger prefix retains every seed, scalar, KEM profile and candidate draw. -/
open OracleComp OracleSpec CoreModels
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformSampler
private theorem vector_bound {A : Type} [SampleableType A] (q : Nat)
    (bounded : ($ᵗ A : ProbComp A).IsTotalQueryBound q) (count : Nat) :
    (SampleableType.vector A count).IsTotalQueryBound (q*count) := by
  induction count with
  | zero => trivial
  | succ count ih =>
    simp only [SampleableType.vector,seq_eq_bind_map,bind_map_left,Nat.mul_succ]
    apply isTotalQueryBound_bind ih
    intro vector
    simpa only [IsTotalQueryBound,isQueryBound_map_iff] using bounded

private theorem function_bound {A : Type} [SampleableType A] (q : Nat)
    (bounded : ($ᵗ A : ProbComp A).IsTotalQueryBound q) (count : Nat) :
    ($ᵗ (Fin count → A) : ProbComp (Fin count → A)).IsTotalQueryBound (q*count) := by
  change ((arrayVectorEquivFin A count) <$> SampleableType.vector A count).IsTotalQueryBound (q*count)
  simpa only [IsTotalQueryBound,isQueryBound_map_iff] using vector_bound q bounded count



/-- The actual key-table sampler draws32 bytes for each slot. -/
theorem keys_bound (count : Nat) :
    ($ᵗ RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.KeyTable count : ProbComp _).IsTotalQueryBound (32 * count) :=
  function_bound 32 (CtxComputationalSecurity.uniformFixedBytes_isTotalQueryBound 32) count

/-- The actual nonce-table sampler draws12 bytes for each slot. -/
theorem nonces_bound (count : Nat) :
    ($ᵗ RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.NonceTable count : ProbComp _).IsTotalQueryBound (12 * count) :=
  function_bound 12 (CtxComputationalSecurity.uniformFixedBytes_isTotalQueryBound 12) count

open PqxdhServerAuthExperiment (Setup)
variable {I KemSK : Type} {base : OracleSpec I}

/-- The actual prefix retains its three32-byte draws and the whole reserved KEM profile. -/
theorem prefix_bound (setup : Setup base KemSK) (caps : RegistrationNativeKemSourceBills.Caps setup)
    (budget : PqxdhDeploymentInterface.Budget) (target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw setup budget target).IsTotalQueryBound
      (96 + (budget.create + 1) * caps.keygen + caps.encapsulate) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw
  have billed := isTotalQueryBound_bind PqxdhJointIdentity.sampleSeed_uniform_bound (fun seed =>
    isTotalQueryBound_bind PqxdhJointGapDh.sampleScalar_uniform (fun scalar =>
      isTotalQueryBound_bind (RegistrationNativePlatformG3UniformSamplerBounds.prior_bound setup budget.create target.2
        caps.keygen caps.encapsulate caps.keygen_bound caps.encapsulate_bound) (fun profile =>
        isTotalQueryBound_bind (CtxComputationalSecurity.uniformFixedBytes_isTotalQueryBound 32) (fun candidate =>
          show (pure (⟨seed,scalar,profile,candidate⟩ : RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.Prefix KemSK) : ProbComp _).IsTotalQueryBound 0 from by trivial))))
  convert billed using 1
  omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformSampler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformSampler.keys_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformSampler.keys_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformSampler.nonces_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformSampler.nonces_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformSampler.prefix_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformSampler.prefix_bound
