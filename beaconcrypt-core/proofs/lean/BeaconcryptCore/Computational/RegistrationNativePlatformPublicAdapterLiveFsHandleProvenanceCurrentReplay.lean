-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceCurrentCore
/-! Both original Current replay checks and stateful reservation preserve successful token provenance from the actual reached source state, including every refusal branch. -/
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

variable (reserve : StateT P ProbComp Bool)

attribute [local irreducible] RegistrationAuthenticationExecutor.begin
local notation "currentH" => acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed reserve index
local notation "OState" => List (Option Handle) × StateH n source P KemSK
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent (begin afterAuthentication)

theorem current_begin_success (authenticated : registration.AuthenticatedInit) (before : OState)
    (result : RustM (Option Nat) × OState) (token : Nat)
    (supported : result ∈ support ((simulateQ currentH (begin authenticated)).run before))
    (successful : result.1 = .ok (some token)) : TokenReceipt before result.2 token := by
  simp only [begin, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨view, first, rest⟩ := supported
  have framed := current_boundary_frame setup checks representation seed selected pairs publicKey challenge exposed index reserve
    .view before view first
  split at rest
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
    simp [rest] at successful
  · exact tokenReceipt_before_frame before view.2 result.2 token framed.1 framed.2
      (current_retained_success setup checks representation seed selected pairs publicKey challenge exposed index reserve
        view.1.control .Fresh authenticated view.2 result token rest successful)

theorem current_after_authentication_success (authenticated : registration.AuthenticatedInit) (before : OState)
    (result : RustM (Option Nat) × OState) (token : Nat)
    (supported : result ∈ support ((simulateQ currentH (afterAuthentication authenticated)).run before))
    (successful : result.1 = .ok (some token)) : TokenReceipt before result.2 token := by
  simp only [afterAuthentication, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨view, first, rest⟩ := supported
  have viewFrame := current_boundary_frame setup checks representation seed selected pairs publicKey challenge exposed index reserve
    .view before view first
  split at rest
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
    simp [rest] at successful
  · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at rest
    obtain ⟨reserved, second, last⟩ := rest
    have reserveFrame := current_boundary_frame setup checks representation seed selected pairs publicKey challenge exposed index reserve
      .reserve view.2 reserved second
    split at last
    · exact tokenReceipt_before_frame before view.2 result.2 token viewFrame.1 viewFrame.2
        (tokenReceipt_before_frame view.2 reserved.2 result.2 token reserveFrame.1 reserveFrame.2
          (current_begin_success setup checks representation seed selected pairs publicKey challenge exposed index reserve
            authenticated reserved.2 result token last successful))
    · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at last
      simp [last] at successful


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_begin_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_begin_success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_after_authentication_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_after_authentication_success
