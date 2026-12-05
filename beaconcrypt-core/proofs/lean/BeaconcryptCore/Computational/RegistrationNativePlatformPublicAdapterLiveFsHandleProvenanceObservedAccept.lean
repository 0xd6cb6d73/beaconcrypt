-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceCurrentAuthentication
/-! The actual observed and public typed Accept wrappers retain the proved successful token occurrence and exact per-call observation list from the original Current execution. -/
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
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent (afterPin accept typedAccept)

theorem accept_observed_success (packet : registration.InitPacket) (before : OState)
    (result : RustM (Option Nat) × OState) (token : Nat)
    (supported : result ∈ support
      ((acceptObservedH setup checks representation seed selected pairs publicKey challenge exposed reserve index packet).run before))
    (successful : result.1 = .ok (some token)) : TokenReceipt before result.2 token :=
  current_typed_accept_success setup checks representation seed selected pairs publicKey challenge exposed index reserve
    packet before result token supported successful

theorem accept_success (packet : registration.InitPacket) (before : StateH n source P KemSK)
    (result : (RustM (Option Nat) × List (Option Handle)) × StateH n source P KemSK) (token : Nat)
    (supported : result ∈ support
      ((acceptH setup checks representation seed selected pairs publicKey challenge exposed reserve index packet).run before))
    (successful : result.1.1 = .ok (some token)) : TokenReceipt ([], before) (result.1.2, result.2) token := by
  simp only [acceptH, runObservedH, StateT.run, support_map] at supported
  obtain ⟨observed, first, rfl⟩ := supported
  exact accept_observed_success setup checks representation seed selected pairs publicKey challenge exposed index reserve
    packet ([], before) observed token first successful


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_observed_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_observed_success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_success
