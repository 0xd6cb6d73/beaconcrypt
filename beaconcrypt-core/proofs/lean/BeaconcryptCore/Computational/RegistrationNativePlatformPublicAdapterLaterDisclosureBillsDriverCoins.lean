-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsDriver
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsServerOld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsBeaconOld
import BeaconcryptCore.Computational.PqxdhServerAuthEntryReductionResources
import BeaconcryptCore.Computational.FinitePartitionQueryBounds
/-! Actual archival entry misses draw the complete108-byte output. The bounded agreement driver combines its one root-service request with its source-derived Old request count; concrete Server and Beacon handlers discharge their primitive coin allowances internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open PqxdhRecordLiftInterface (effectKind)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old Spec Frame drive)
variable {n : Nat} {I KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- Every actual entry-cache miss samples the original full output; hits, literal/refused requests and missing admission use at most the same108 draws. -/
theorem receive_coins (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive kdf hmac selected).run before).IsQueryBoundP
      (fun effect => effectKind effect = .coin) 108 := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive
  dsimp only [StateT.run]
  split
  · split
    · trivial
    · simpa only [isQueryBoundP_map_iff,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins, ite_true] using
        (RegistrationWorldCoinCompiler.env_bound (n := n) _ 108 PqxdhServerAuthEntryFactor.entry_output_uniform .coin)
  · trivial

private def driverClass : Spec.Domain → Fin 2
  | .inl _ => 0
  | .inr _ => 1

private theorem driver_class_bound (fuel : Nat) (frame : Frame) (kind : Fin 2) :
    (drive fuel frame).IsQueryBoundP (fun query => driverClass query = kind) (![1, fuel] kind) := by
  fin_cases kind
  · exact (isQueryBoundP_congr_pred (p := RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.IsRoot)
      (p' := fun query => driverClass query = 0)
      (fun query => by cases query <;> simp [driverClass, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.IsRoot])).mp
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.drive_roots fuel frame)
  · exact (isQueryBoundP_congr_pred (p := DriverOld) (p' := fun query => driverClass query = 1)
      (fun query => by cases query <;> simp [driverClass, DriverOld])).mp (driver_old_bound fuel frame)

private theorem driver_coins (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : QueryImpl Old (StateT (Tail n source KemSK P) (OracleComp (PqxdhRecordLiftInterface.EnvEffects n))))
    (qOld : Nat) (oldBound : ∀ query before, ((old query).run before).IsQueryBoundP
      (fun effect => effectKind effect = .coin) qOld)
    (fuel : Nat) (frame : Frame) (before : State n source KemSK P) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler kdf hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old)) (drive fuel frame)).run before).IsQueryBoundP
      (fun effect => effectKind effect = .coin) (fuel * qOld + 108) := by
  have total : (∑ kind : Fin 2, ![108, qOld] kind * ![1, fuel] kind) = fuel * qOld + 108 := by
    simp [Fin.sum_univ_succ, Nat.mul_comm, Nat.add_comm]
  rw [← total]
  apply FinitePartitionQueryBounds.weighted_bound driverClass ![108, qOld] ![1, fuel] _ _ _
    (driver_class_bound fuel frame)
  intro query current
  cases query with
  | inl selected => exact receive_coins kdf hmac selected current
  | inr query =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld,
      StateT.run, isQueryBoundP_map_iff]
    exact oldBound query _

/-- The actual Server reference driver derives its operational coin allowance from the original encapsulation sampler alone. -/
theorem driver_server_coins (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (seed : PqxdhJointIdentity.IdentitySeed) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (qEncap : Nat) (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (fuel : Nat) (frame : Frame) (before : State n source KemSK P) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler setup.source hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation seed
          selected pairs publicKey challenge exposed))) (drive fuel frame)).run before).IsQueryBoundP
      (fun effect => effectKind effect = .coin) (fuel * (32 + qEncap) + 108) :=
  driver_coins setup.source hmac _ (32 + qEncap)
    (agreement_server_coins setup checks representation seed selected pairs publicKey challenge exposed qEncap encapBound)
    fuel frame before

/-- The actual Beacon reference driver uses at most one complete entry-output draw; all its Old primitives are coin-free under the original functional-decapsulation input. -/
theorem driver_beacon_coins (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (fuel : Nat) (frame : Frame) (before : State n source KemSK P) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler setup.source hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey
          challenge exposed owner oneTime))) (drive fuel frame)).run before).IsQueryBoundP
      (fun effect => effectKind effect = .coin) 108 := by
  simpa only [Nat.mul_zero, Nat.zero_add] using
    (driver_coins setup.source hmac _ 0
      (agreement_beacon_coins setup selected pairs publicKey challenge exposed owner oneTime functional) fuel frame before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.receive_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.receive_coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.driver_server_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.driver_server_coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.driver_beacon_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.driver_beacon_coins
