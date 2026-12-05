-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSide

/-! The complete original Accept controller composes its actual driver, reference retention and finite side requests. Their concrete floor laws are supplied internally through the unchanged observed computation; the outer wrapper returns its actual observations and same reached Native with no caller syntax, source or frame certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorAccept
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (reserveRegistration : StateT P ProbComp Bool)

/-- The actual complete Accept handler supplies each concrete driver/retention/side floor internally. -/
theorem handler_floor (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : ServerFloorH before.2.1.1)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((Component.ServerAccept.acceptHandler setup checks representation seed selected pairs
      publicKey challenge exposed reserveRegistration rootIndex query).run before)) : ServerFloorH result.2.2.1.1 := by
  rcases query with (query | ready) | query
  · exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorDriver.server_driver setup checks representation seed
      selected pairs publicKey challenge exposed rootIndex query before held result reached
  · change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$>
      (Component.ServerAccept.retain ready).run before.2) at reached
    rw [support_map] at reached
    obtain ⟨actual, called, rfl⟩ := reached
    exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSide.retain ready before.2 held actual called
  · exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSide.side setup reserveRegistration query before held result reached

private theorem program_floor (rootIndex : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec A)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : ServerFloorH before.2.1.1)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((simulateQ (Component.ServerAccept.acceptHandler setup checks representation seed selected pairs
      publicKey challenge exposed reserveRegistration rootIndex) work).run before)) : ServerFloorH result.2.2.1.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      have actual := handler_floor setup checks representation seed selected pairs publicKey challenge exposed
        reserveRegistration rootIndex query before held middle called
      exact ih middle.1 middle.2 actual result continued

section ConcreteAccept
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept

/-- The actual original typed Accept controller retains its full reached observation/State floor without a caller query restriction. -/
theorem observed_floor (rootIndex : Nat) (packet : registration.InitPacket)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : ServerFloorH before.2.1.1)
    (result : RustM (Option Nat) × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((Component.ServerAccept.observed setup checks representation seed selected pairs
      publicKey challenge exposed reserveRegistration rootIndex packet).run before)) : ServerFloorH result.2.2.1.1 := by
  unfold Component.ServerAccept.observed at reached
  exact program_floor setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration
    rootIndex (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet) before held result reached

/-- Complete actual public Accept returns its same observations and reached State with the Server floor. -/
theorem accept_floor (rootIndex : Nat) (packet : registration.InitPacket)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (RustM (Option Nat) × List (Option CellService.Handle)) × State n source P KemSK)
    (reached : result ∈ support ((Component.ServerAccept.accept setup checks representation seed selected pairs
      publicKey challenge exposed reserveRegistration rootIndex packet).run before)) : ServerFloorH result.2.1.1 := by
  simp only [Component.ServerAccept.accept, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact observed_floor setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration
    rootIndex packet ([], before) held actual called

end ConcreteAccept

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorAccept.handler_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorAccept.handler_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorAccept.handler_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorDriver.server_driver,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSide.retain,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSide.side]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorAccept.observed_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorAccept.observed_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorAccept.observed_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorAccept.handler_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorAccept.accept_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorAccept.accept_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorAccept.accept_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorAccept.observed_floor]
