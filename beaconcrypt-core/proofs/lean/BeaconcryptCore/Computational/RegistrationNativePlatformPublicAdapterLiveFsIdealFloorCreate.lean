-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves

/-! The original Create program supplies its own exact coin, provider-create and append-owner scope. Those actual callbacks and the complete owner/environment commit preserve the installed Server peer floor, without a caller syntax, callback or execution certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCreate
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

private theorem scoped_program {J S B : Type} {spec : OracleSpec J}
    (implementation : QueryImpl spec (StateT S (OracleComp ServiceSpec))) (holds : S → Prop)
    (allowed : J → Prop)
    (step : ∀ query, allowed query → ∀ before, holds before →
      ∀ result ∈ support ((implementation query).run before), holds result.2)
    (work : OracleComp spec B) (scope : AllQueriesSatisfy work allowed)
    (before : S) (initial : holds before) (result : B × S)
    (reached : result ∈ support ((simulateQ implementation work).run before)) : holds result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure answer =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact initial
  | query_bind query suffix ih =>
      obtain ⟨selected, remaining⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp scope
      rw [OracleComp.run_simulateQ_query_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      exact ih middle.1 (remaining middle.1) middle.2 (step query selected before initial middle called) result continued

private theorem beacon_commit
    (work : StateT (RegistrationNativeBeaconFrontend.State source) (StateT Env (ServiceM n source P KemSK)) A)
    (body : ∀ owners environment before, ServerFloorH before.1.1 →
      ∀ result ∈ support (((work.run owners).run environment).run before), ServerFloorH result.2.1.1)
    (before : State n source P KemSK) (initial : ServerFloorH before.1.1)
    (result : A × State n source P KemSK)
    (reached : result ∈ support ((beaconWork work).run before)) : ServerFloorH result.2.1.1 := by
  simp only [beaconWork, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨entered, got, executed, ran, current, read, stored, put, returned⟩ := reached
  have enteredFloor := (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.get_native before initial entered got).2
  have executedFloor := body _ _ entered.2 enteredFloor executed ran
  have currentFloor := (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.get_native executed.2 executedFloor current read).1
  have storedFloor := RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.put_native
    ({current.1 with beacons := executed.1.1.2, server := {current.1.server with world := withEnv current.1.server.world executed.1.2}} : Native n source P)
    currentFloor current.2 stored put
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact storedFloor

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

/-- The actual Create program supplies every original allowed-query callback law internally for every entered owner list. -/
theorem program_floor (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) (before : State n source P KemSK)
    (held : ServerFloorH before.1.1)
    (result : (RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK)
    (reached : result ∈ support ((simulateQ (BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
      (BeaconCreate.program setup edPin mlPin keyId owners)).run before)) : ServerFloorH result.2.1.1 := by
  apply scoped_program _ (fun state : State n source P KemSK => ServerFloorH state.1.1)
    (BeaconCreate.QueryAllowed edPin keyId) ?_ _ (BeaconCreate.program_queries setup edPin mlPin keyId owners)
    before held result reached
  intro query permitted state initial actual ran
  rcases permitted with ⟨coin, rfl⟩ | rfl | rfl
  · exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.uniform coin state initial actual ran
  · exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.routed_kem setup selected pairs publicKey challenge false
      (.inr (.inl .create)) state initial actual ran
  · exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.append_owner keyId edPin .fresh state initial actual ran

/-- Complete actual Create commits its returned owner and environment over the same reached Native, with the floor supplied internally. -/
theorem create_floor (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : RustM (Option Nat) × State n source P KemSK)
    (reached : result ∈ support ((BeaconCreate.create setup checks representation created selected pairs publicKey challenge
      edPin mlPin keyId).run before)) : ServerFloorH result.2.1.1 := by
  unfold BeaconCreate.create at reached
  apply beacon_commit _ ?_ before held result reached
  intro owners environment state initial actual ran
  change actual ∈ support (((fun value => (value, environment)) <$>
    simulateQ (BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
      (BeaconCreate.program setup edPin mlPin keyId owners)).run state) at ran
  rw [StateT.run_map, support_map] at ran
  obtain ⟨returned, called, rfl⟩ := ran
  exact program_floor setup checks representation created selected pairs publicKey challenge
    edPin mlPin keyId owners state initial returned called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCreate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCreate.program_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCreate.program_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCreate.program_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_queries]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCreate.create_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCreate.create_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCreate.create_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCreate.program_floor]
