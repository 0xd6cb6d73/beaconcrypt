-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsSide
/-! The complete actual Current Accept invariant is assembled from literal side operations and the checked entry-to-retention client, preserving every replay, authentication and reservation branch. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

attribute [local irreducible] RegistrationAuthenticationExecutor.begin

section Current
variable {I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
variable (reserve : StateT P ProbComp Bool) (index : Nat)
local notation "currentH" => acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed reserve index
local notation "OState" => List (Option Handle) × StateH n source P KemSK
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent (Boundary boundary retainLift begin afterAuthentication afterPin accept typedAccept)

/-- The actual Current boundary channel preserves the invariant using its concrete side handler. -/
theorem current_boundary_inv (query : Boundary.Domain) (before : OState)
    (result : Boundary.Range query × OState) (prior : InvW setup.hmac before.2)
    (supported : result ∈ support ((simulateQ currentH (boundary query)).run before)) : InvW setup.hmac result.2.2 := by
  simp only [boundary, simulateQ_spec_query, acceptHandlerH] at supported
  exact server_side_inv setup reserve query before result prior supported

/-- The exact lifted Current retained client uses its own derived entry completion. -/
theorem current_retained_inv (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) (before : OState)
    (result : RustM (Option Nat) × OState) (prior : InvW setup.hmac before.2)
    (supported : result ∈ support ((simulateQ currentH (simulateQ retainLift
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated))).run before)) :
    InvW setup.hmac result.2.2 := by
  rw [← QueryImpl.simulateQ_compose] at supported
  exact accept_client_inv setup checks representation seed selected pairs publicKey challenge exposed reserve index
    control status authenticated before result prior supported

/-- The actual second replay check either refuses unchanged or executes the checked retained client from its reached control state. -/
theorem current_begin_inv (authenticated : registration.AuthenticatedInit) (before : OState)
    (result : RustM (Option Nat) × OState) (prior : InvW setup.hmac before.2)
    (supported : result ∈ support ((simulateQ currentH (begin authenticated)).run before)) : InvW setup.hmac result.2.2 := by
  simp only [begin, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨view, first, rest⟩ := supported
  have reached := current_boundary_inv setup checks representation seed selected pairs publicKey challenge exposed reserve index
    .view before view prior first
  split at rest
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
    exact rest.symm ▸ reached
  · exact current_retained_inv setup checks representation seed selected pairs publicKey challenge exposed reserve index
      view.1.control .Fresh authenticated view.2 result reached rest

/-- The original first replay check and stateful reservation preserve the invariant on every refusal and continuation. -/
theorem current_after_authentication_inv (authenticated : registration.AuthenticatedInit) (before : OState)
    (result : RustM (Option Nat) × OState) (prior : InvW setup.hmac before.2)
    (supported : result ∈ support ((simulateQ currentH (afterAuthentication authenticated)).run before)) : InvW setup.hmac result.2.2 := by
  simp only [afterAuthentication, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨view, first, rest⟩ := supported
  have reached := current_boundary_inv setup checks representation seed selected pairs publicKey challenge exposed reserve index
    .view before view prior first
  split at rest
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
    exact rest.symm ▸ reached
  · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at rest
    obtain ⟨reserved, second, last⟩ := rest
    have admitted := current_boundary_inv setup checks representation seed selected pairs publicKey challenge exposed reserve index
      .reserve view.2 reserved reached second
    split at last
    · exact current_begin_inv setup checks representation seed selected pairs publicKey challenge exposed reserve index
        authenticated reserved.2 result admitted last
    · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at last
      exact last.symm ▸ admitted

/-- Actual pin and authentication results preserve every original failure, rejection and successful continuation. -/
theorem current_after_pin_inv (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) (before : OState)
    (result : RustM (Option Nat) × OState) (prior : InvW setup.hmac before.2)
    (supported : result ∈ support ((simulateQ currentH (afterPin packet pin)).run before)) : InvW setup.hmac result.2.2 := by
  cases pin with
  | fail error =>
      simp only [afterPin, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ prior
  | div =>
      simp only [afterPin, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ prior
  | ok optional =>
      cases optional with
      | none =>
          simp only [afterPin, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
          exact supported.symm ▸ prior
      | some pin =>
          simp only [afterPin, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
          obtain ⟨checked, first, rest⟩ := supported
          have reached := current_boundary_inv setup checks representation seed selected pairs publicKey challenge exposed reserve index
            (.authenticate pin packet) before checked prior first
          cases answer : checked.1 with
          | fail error =>
              simp only [answer, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
              exact rest.symm ▸ reached
          | div =>
              simp only [answer, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
              exact rest.symm ▸ reached
          | ok pair =>
              rcases pair with ⟨events, authentication⟩
              cases authentication
              case Accepted authenticated =>
                exact current_after_authentication_inv setup checks representation seed selected pairs publicKey challenge exposed reserve index
                  authenticated checked.2 result reached (by simpa only [answer] using rest)
              all_goals
                simp only [answer, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
                exact rest.symm ▸ reached

/-- The actual source pin lookup and authentication branches preserve the full invariant through Accept. -/
theorem current_accept_inv (packet : registration.InitPacket) (before : OState)
    (result : RustM (Option Nat) × OState) (prior : InvW setup.hmac before.2)
    (supported : result ∈ support ((simulateQ currentH (accept packet)).run before)) : InvW setup.hmac result.2.2 := by
  simp only [accept, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨pin, first, rest⟩ := supported
  exact current_after_pin_inv setup checks representation seed selected pairs publicKey challenge exposed reserve index
    packet pin.1 pin.2 result
    (current_boundary_inv setup checks representation seed selected pairs publicKey challenge exposed reserve index
      .pin before pin prior first) rest

/-- The complete actual typed Accept, including its mandatory parsed-attempt tick, derives preservation with no caller callback law. -/
theorem current_typed_accept_inv (packet : registration.InitPacket) (before : OState)
    (result : RustM (Option Nat) × OState) (prior : InvW setup.hmac before.2)
    (supported : result ∈ support ((simulateQ currentH (typedAccept packet)).run before)) : InvW setup.hmac result.2.2 := by
  simp only [typedAccept, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨tick, first, rest⟩ := supported
  exact current_accept_inv setup checks representation seed selected pairs publicKey challenge exposed reserve index
    packet tick.2 result
    (current_boundary_inv setup checks representation seed selected pairs publicKey challenge exposed reserve index
      .tick before tick prior first) rest

/-- The actual observed Accept implementation inherits the complete typed source AST invariant. -/
theorem accept_observed_inv (packet : registration.InitPacket) (before : OState)
    (result : RustM (Option Nat) × OState) (prior : InvW setup.hmac before.2)
    (supported : result ∈ support ((acceptObservedH setup checks representation seed selected pairs publicKey challenge exposed reserve index packet).run before)) :
    InvW setup.hmac result.2.2 :=
  current_typed_accept_inv setup checks representation seed selected pairs publicKey challenge exposed reserve index
    packet before result prior supported

/-- Complete actual Accept preserves the invariant while returning its original reply followed by root observations. -/
theorem accept_inv (packet : registration.InitPacket) (before : StateH n source P KemSK)
    (result : (RustM (Option Nat) × List (Option Handle)) × StateH n source P KemSK)
    (prior : InvW setup.hmac before)
    (supported : result ∈ support ((acceptH setup checks representation seed selected pairs publicKey challenge exposed reserve index packet).run before)) :
    InvW setup.hmac result.2 := by
  simp only [acceptH, runObservedH, StateT.run, support_map] at supported
  obtain ⟨observed, first, rfl⟩ := supported
  exact accept_observed_inv setup checks representation seed selected pairs publicKey challenge exposed reserve index
    packet ([], before) observed prior first

/-- Actual cell interpretation preserves the complete Accept state invariant with no supplied method law. -/
theorem accept_inv_simulated (cells : QueryImpl CellSpec ProbComp) (packet : registration.InitPacket)
    (before : StateH n source P KemSK)
    (result : (RustM (Option Nat) × List (Option Handle)) × StateH n source P KemSK)
    (prior : InvW setup.hmac before)
    (supported : result ∈ support (simulateQ cells
      ((acceptH setup checks representation seed selected pairs publicKey challenge exposed reserve index packet).run before))) :
    InvW setup.hmac result.2 :=
  accept_inv setup checks representation seed selected pairs publicKey challenge exposed reserve index
    packet before result prior (PqxdhDeploymentEnvironment.support_simulateQ_subset cells _ supported)

end Current
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_boundary_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_boundary_inv
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_retained_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_retained_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_begin_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_begin_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_after_authentication_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_after_authentication_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_after_pin_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_after_pin_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_accept_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_accept_inv
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_typed_accept_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_typed_accept_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_observed_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_observed_inv
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_inv
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_inv_simulated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_inv_simulated

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_inv_simulated includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_drive_inv, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_reference_inv, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_side_inv]
