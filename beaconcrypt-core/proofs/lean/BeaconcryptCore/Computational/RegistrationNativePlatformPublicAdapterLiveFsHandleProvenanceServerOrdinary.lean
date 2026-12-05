-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceCompletionReceipt
/-! Ordinary steps of the actual bounded Server driver preserve its observation prefix and root-reference receipts. The structural program fact is derived from the actual handler without a caller frame contract. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

variable {I Value : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable (exposed : Bool) (index : Nat)

theorem server_old_program_frame
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old Value)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Value × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((simulateQ
      (serverDriverH setup checks representation seed selected pairs publicKey challenge exposed index)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift work)).run before)) :
    result.2.1 = before.1 ∧ ReferenceFrame before.2 result.2.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    exact supported.symm ▸ ⟨rfl, referenceFrame_refl before.2⟩
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift,
      StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, first, rest⟩ := supported
    simp only [serverDriverH, lift_observed_run, support_map] at first
    obtain ⟨leaf, leafSupport, rfl⟩ := first
    have frame := server_old_frame setup checks representation seed selected pairs publicKey challenge exposed
      query before.2 leaf leafSupport
    have preserved := ih leaf.1 (before.1, leaf.2) result rest
    exact ⟨preserved.1, referenceFrame_trans before.2 leaf.2 result.2.2 frame preserved.2⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.server_old_program_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.server_old_program_frame
