-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld

/-! The actual classical backend, provider routing, request journal, Beacon coins and typed Beacon installation preserve the installed Server peer floor. Their complete failure poststates and original accounting remain present, and every concrete callback law is supplied internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters (RecordFloor native_floor)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

/-- The actual classical auxiliary backend retains every outcome while replacing only auxiliary storage. -/
theorem auxiliary (work : StateT RegistrationServerRoleBackend.State ProbComp A)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : A × State n source P KemSK)
    (reached : result ∈ support ((ServerAccept.auxiliary work).run before)) :
    ServerFloorH result.2.1.1 := by
  dsimp only [ServerAccept.auxiliary, finishNative, nativeWork, StateT.run] at reached
  simp only [Functor.map_map, support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  exact held

/-- Every literal Server classical primitive uses that same auxiliary-only backend. -/
theorem primitive (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : RegistrationNativeKemInterface.OtherSpec.Range query × State n source P KemSK)
    (reached : result ∈ support ((ServerAccept.primitive setup checks representation seed query).run before)) :
    ServerFloorH result.2.1.1 :=
  auxiliary _ before held result reached

/-- The actual request journal changes only the request list at its original Get and Put boundaries. -/
theorem journal (request : RegistrationAgreementExecutor.Request)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : Unit × State n source P KemSK)
    (reached : result ∈ support ((ServerAccept.journal request).run before)) :
    ServerFloorH result.2.1.1 := by
  simp only [ServerAccept.journal, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨current, got, continued⟩ := reached
  have returned := (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.get_native before held current got).1
  apply RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.put_native _ ?_ current.2 result continued
  exact returned

/-- The original Beacon coin boundary retains its concrete charged and masked World sampler. -/
theorem beacon_coins (coin : unifSpec.Domain) (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : unifSpec.Range coin × State n source P KemSK)
    (reached : result ∈ support ((BeaconFinish.beaconCoins coin).run before)) :
    ServerFloorH result.2.1.1 :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.uniform coin before held result reached

/-- Every actual guarded typed Beacon installation retains all stored Server peers. -/
theorem beacon_install (owner : Nat) (shell : BeaconShell) (kernel : Kernel)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : Bool × State n source P KemSK)
    (reached : result ∈ support ((BeaconFinish.beaconInstallWord owner shell kernel).run before)) :
    ServerFloorH result.2.1.1 := by
  dsimp only [BeaconFinish.beaconInstallWord, StateT.run] at reached
  simp only [support_pure, Set.mem_singleton_iff] at reached
  subst result
  apply (native_floor _).mpr
  change RecordFloor (installBeaconKernel owner shell kernel before.1.1.server.world.world).2
  simp only [installBeaconKernel]
  split <;> exact (native_floor _).mp held

/-- Original provider work retains every private provider reply and poststate while keeping the entered Native. -/
theorem provider (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : A × State n source P KemSK)
    (reached : result ∈ support ((Component.provider work).run before)) :
    ServerFloorH result.2.1.1 := by
  dsimp only [Component.provider, cellWork, providerWork, StateT.run] at reached
  rw [simulateQ_map, support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  exact held

/-- All actual ordinary or exposed KEM routes use the original provider-only callback. -/
theorem routed_kem (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × State n source P KemSK)
    (reached : result ∈ support ((routedKem setup selected pairs publicKey challenge exposed query).run before)) :
    ServerFloorH result.2.1.1 := by
  cases query with
  | inl request =>
      exact provider _ before held result reached
  | inr request =>
      cases request with
      | inl request => exact provider _ before held result reached
      | inr key =>
          cases exposed <;>
            simp only [routedKem, kemProvider, Bool.false_eq_true, ite_false, ite_true] at reached <;>
            exact provider _ before held result reached

/-- An optional secret read retains the same literal entered provider route and Native floor. -/
theorem read_kem (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (handle : Nat)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : Option KemSK × State n source P KemSK)
    (reached : result ∈ support ((readKem setup selected pairs publicKey challenge handle).run before)) :
    ServerFloorH result.2.1.1 :=
  routed_kem setup selected pairs publicKey challenge false (.inr (.inl (.reveal handle))) before held result reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.auxiliary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.auxiliary

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.auxiliary includes [
  support_map]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.primitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.primitive

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.primitive includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.auxiliary]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.journal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.journal

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.journal includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.put_native]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.beacon_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.beacon_coins

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.beacon_coins includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.uniform]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.beacon_install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.beacon_install

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.beacon_install includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.native_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.provider' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.provider

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.provider includes [
  support_map]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.routed_kem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.routed_kem

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.routed_kem includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.provider]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.read_kem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.read_kem

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.read_kem includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.routed_kem]
