-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceCurrentNoneReplay
/-! Actual pin lookup, authentication and parsed-attempt tick preserve old Server slots on every decoded no-token outcome. Accepted authentication reaches the original replay/reservation/retained continuation unchanged. -/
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

theorem current_after_pin_none (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) (before : OState)
    (result : RustM (Option Nat) × OState)
    (supported : result ∈ support ((simulateQ currentH (afterPin packet pin)).run before))
    (noToken : RegistrationNativeRawAdapter.resultOption result.1 = none) :
    result.2.2.1.1.server.sessions = before.2.1.1.server.sessions := by
  cases pin with
  | fail error | div =>
      simp only [afterPin, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ rfl
  | ok optional =>
      cases optional with
      | none =>
          simp only [afterPin, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
          exact supported.symm ▸ rfl
      | some pin =>
          simp only [afterPin, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
          obtain ⟨checked, first, rest⟩ := supported
          have framed := current_boundary_frame setup checks representation seed selected pairs publicKey challenge exposed index reserve
            (.authenticate pin packet) before checked first
          cases answer : checked.1 with
          | fail error | div =>
              simp only [answer, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
              exact rest.symm ▸ framed.2.sessions
          | ok pair =>
              rcases pair with ⟨events, authentication⟩
              cases authentication
              case Accepted authenticated =>
                exact (current_after_authentication_none setup checks representation seed selected pairs publicKey challenge exposed index reserve
                  authenticated checked.2 result (by simpa only [answer] using rest) noToken).trans framed.2.sessions
              all_goals
                simp only [answer, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
                exact rest.symm ▸ framed.2.sessions

theorem current_accept_none (packet : registration.InitPacket) (before : OState)
    (result : RustM (Option Nat) × OState)
    (supported : result ∈ support ((simulateQ currentH (accept packet)).run before))
    (noToken : RegistrationNativeRawAdapter.resultOption result.1 = none) :
    result.2.2.1.1.server.sessions = before.2.1.1.server.sessions := by
  simp only [accept, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨pin, first, rest⟩ := supported
  have framed := current_boundary_frame setup checks representation seed selected pairs publicKey challenge exposed index reserve
    .pin before pin first
  exact (current_after_pin_none setup checks representation seed selected pairs publicKey challenge exposed index reserve
    packet pin.1 pin.2 result rest noToken).trans framed.2.sessions

theorem current_typed_accept_none (packet : registration.InitPacket) (before : OState)
    (result : RustM (Option Nat) × OState)
    (supported : result ∈ support ((simulateQ currentH (typedAccept packet)).run before))
    (noToken : RegistrationNativeRawAdapter.resultOption result.1 = none) :
    result.2.2.1.1.server.sessions = before.2.1.1.server.sessions := by
  simp only [typedAccept, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨tick, first, rest⟩ := supported
  have framed := current_boundary_frame setup checks representation seed selected pairs publicKey challenge exposed index reserve
    .tick before tick first
  exact (current_accept_none setup checks representation seed selected pairs publicKey challenge exposed index reserve
    packet tick.2 result rest noToken).trans framed.2.sessions

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_after_pin_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_after_pin_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_accept_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_accept_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_typed_accept_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_typed_accept_none
