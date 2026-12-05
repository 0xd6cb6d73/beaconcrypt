-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsAgreementFrame
/-! Observed and Beacon-local lifting retain the exact reached persistent state and original local fields around agreement work. -/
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

private theorem lift_run_map {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (before : S) : (StateT.lift work : StateT S m A).run before = (fun value => (value, before)) <$> work := by
  simpa only [bind_pure_comp] using StateT.run_lift work before

/-- Actual observed lifting preserves the original local observations around the reached complete private state. -/
theorem lift_observed_run {Value : Type}
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (before : List (Option Handle) × StateH n source P KemSK) :
    (liftObservedH work).run before = (fun result => (result.1, (before.1, result.2))) <$> work.run before.2 := rfl

/-- Beacon-local lifting preserves both actual local fields and the complete reached observed private state. -/
theorem beacon_base_run {Value : Type}
    (work : OM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    (((beaconBaseH work).run owners).run environment).run before =
      (fun result => (((result.1, owners), environment), result.2)) <$> work.run before := by
  simp only [beaconBaseH, lift_run_map, StateT.run_map, Functor.map_map]

/-- The actual Server root driver masks at the original journal boundary before invoking the same root-presence leaf. -/
theorem server_driver_root_run {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (index : Nat) (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Request)
    (before : List (Option Handle) × StateH n source P KemSK) :
    (serverDriverH setup checks representation seed selected pairs publicKey challenge exposed index (.inl query)).run before =
      (rootProgramH setup.hmac index query).run
        (before.1, ((maskNativeH before.2.1.1, before.2.1.2), before.2.2)) := by
  simp only [serverDriverH, StateT.run_bind, lift_observed_run, server_root_run, map_pure, pure_bind]

/-- Every actual Server driver query preserves the complete invariant through the root leaf or its concrete ordinary program. -/
theorem server_driver_inv {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (index : Nat) (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      (List (Option Handle) × StateH n source P KemSK)) (prior : InvW setup.hmac before.2)
    (supported : result ∈ support ((serverDriverH setup checks representation seed selected pairs publicKey challenge exposed index query).run before)) :
    InvW setup.hmac result.2.2 := by
  cases query with
  | inl rootQuery =>
      rw [server_driver_root_run setup checks representation seed selected pairs publicKey challenge exposed index rootQuery before] at supported
      exact program_inv setup.hmac index rootQuery
        (before.1, ((maskNativeH before.2.1.1, before.2.1.2), before.2.2)) result
        (inv_mask setup.hmac before.2 prior) supported
  | inr oldQuery =>
      simp only [serverDriverH, lift_observed_run, support_map] at supported
      obtain ⟨actual, first, rfl⟩ := supported
      exact referenceFrame_inv setup.hmac before.2 actual.2 prior
        (server_old_frame setup checks representation seed selected pairs publicKey challenge exposed oldQuery before.2 actual first)

/-- Every finite actual Server root-reference program preserves the invariant, with all step obligations discharged internally. -/
theorem server_program_inv {I Value : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (index : Nat) (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Value × (List (Option Handle) × StateH n source P KemSK)) (prior : InvW setup.hmac before.2)
    (supported : result ∈ support ((simulateQ
      (serverDriverH setup checks representation seed selected pairs publicKey challenge exposed index) work).run before)) :
    InvW setup.hmac result.2.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ prior
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨actual, first, rest⟩ := supported
      exact ih actual.1 actual.2 result
        (server_driver_inv setup checks representation seed selected pairs publicKey challenge exposed index query before actual prior first) rest

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.beacon_base_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.beacon_base_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_driver_root_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_driver_root_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_driver_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_driver_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_program_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_program_inv

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_program_inv includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.program_inv, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.inv_mask, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_old_frame]
