-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceCurrentReplay
/-! The original pin, mandatory authentication and parsed-attempt tick derive successful token provenance through all actual Current branches. No successful-admission or source callback contract is supplied. -/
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

theorem current_after_pin_success (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) (before : OState)
    (result : RustM (Option Nat) × OState) (token : Nat)
    (supported : result ∈ support ((simulateQ currentH (afterPin packet pin)).run before))
    (successful : result.1 = .ok (some token)) : TokenReceipt before result.2 token := by
  cases pin with
  | fail error =>
    simp only [afterPin, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    simp [supported] at successful
  | div =>
    simp only [afterPin, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    simp [supported] at successful
  | ok optional =>
    cases optional with
    | none =>
      simp only [afterPin, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      simp [supported] at successful
    | some pin =>
      simp only [afterPin, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨checked, first, rest⟩ := supported
      have framed := current_boundary_frame setup checks representation seed selected pairs publicKey challenge exposed index reserve
        (.authenticate pin packet) before checked first
      cases answer : checked.1 with
      | fail error =>
        simp only [answer, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        simp [rest] at successful
      | div =>
        simp only [answer, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        simp [rest] at successful
      | ok pair =>
        rcases pair with ⟨events, authentication⟩
        cases authentication
        case Accepted authenticated =>
          exact tokenReceipt_before_frame before checked.2 result.2 token framed.1 framed.2
            (current_after_authentication_success setup checks representation seed selected pairs publicKey challenge exposed index reserve
              authenticated checked.2 result token (by simpa only [answer] using rest) successful)
        all_goals
          simp only [answer, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
          simp [rest] at successful

theorem current_accept_success (packet : registration.InitPacket) (before : OState)
    (result : RustM (Option Nat) × OState) (token : Nat)
    (supported : result ∈ support ((simulateQ currentH (accept packet)).run before))
    (successful : result.1 = .ok (some token)) : TokenReceipt before result.2 token := by
  simp only [accept, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨pin, first, rest⟩ := supported
  have framed := current_boundary_frame setup checks representation seed selected pairs publicKey challenge exposed index reserve
    .pin before pin first
  exact tokenReceipt_before_frame before pin.2 result.2 token framed.1 framed.2
    (current_after_pin_success setup checks representation seed selected pairs publicKey challenge exposed index reserve
      packet pin.1 pin.2 result token rest successful)


theorem current_typed_accept_success (packet : registration.InitPacket) (before : OState)
    (result : RustM (Option Nat) × OState) (token : Nat)
    (supported : result ∈ support ((simulateQ currentH (typedAccept packet)).run before))
    (successful : result.1 = .ok (some token)) : TokenReceipt before result.2 token := by
  simp only [typedAccept, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨tick, first, rest⟩ := supported
  have framed := current_boundary_frame setup checks representation seed selected pairs publicKey challenge exposed index reserve
    .tick before tick first
  exact tokenReceipt_before_frame before tick.2 result.2 token framed.1 framed.2
    (current_accept_success setup checks representation seed selected pairs publicKey challenge exposed index reserve
      packet tick.2 result token rest successful)


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_after_pin_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_after_pin_success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_accept_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_accept_success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_typed_accept_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_typed_accept_success
