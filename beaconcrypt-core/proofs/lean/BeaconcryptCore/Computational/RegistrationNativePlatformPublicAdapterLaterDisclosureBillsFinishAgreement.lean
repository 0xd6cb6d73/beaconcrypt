-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFinishPost
/-! Actual Beacon agreement leaves, including early-provider KEM routing and entry misses, use source coins and local work but no shared hash. This statement holds for all optional primitive responses. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env)
variable {n : Nat} {I KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

private theorem simulate_hash_zero {K S X : Type} {spec : OracleSpec K}
    (impl : QueryImpl spec (StateT S (Env n))) (work : OracleComp spec X)
    (step : ∀ query, HashBound (impl query) 0) : HashBound (simulateQ impl work) 0 := by
  intro before
  exact (isQueryBoundP_false work 0).simulateQ_run_of_step
    (fun _ impossible => impossible.elim) (fun query _ current => step query current) before

/-- Every actual Beacon agreement primitive is pure or source coins, regardless of provider routing or optional primitive failure. -/
theorem kernel_beacon_hash (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain) :
    HashBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon
      (n := n) (P := P) setup selected pairs publicKey challenge exposed owner oneTime query) 0 := by
  intro before
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon
  split
  · simp only [StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff]
    exact coins_hash _
  · split
    · exact coins_hash _
    · simp only [StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff]
      exact coins_hash _
  · exact coins_hash _
  · trivial

/-- Every actual Beacon agreement query changes only its local journal and uses hash-free source primitives. -/
theorem agreement_beacon_hash (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain) :
    HashBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon
      (n := n) (P := P) setup selected pairs publicKey challenge exposed owner oneTime query) 0 := by
  intro before
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon
  exact simulate_hash_zero _ _
    (kernel_beacon_hash (P := P) setup selected pairs publicKey challenge exposed owner oneTime) _

/-- Actual entry refusal, cache hit and full-output miss sampling add no shared hash. -/
theorem receive_hash (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain) :
    HashBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive
      (n := n) (mlSource := source) (KemSK := KemSK) (P := P) kdf hmac selected) 0 := by
  intro before
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive
  dsimp only [StateT.run]
  split
  · split
    · trivial
    · simpa only [isQueryBoundP_map_iff] using coins_hash (n := n) _
  · trivial

/-- Every actual Beacon agreement driver program has zero shared hashes, including entry misses and all early-provider source effects. -/
theorem driver_beacon_hash {X : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec X) :
    HashBound (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler setup.source hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon
          (n := n) (P := P) setup selected pairs publicKey challenge exposed owner oneTime))) work) 0 := by
  apply simulate_hash_zero
  intro query
  cases query with
  | inl selected => exact receive_hash setup.source hmac selected
  | inr query =>
    intro before
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld, StateT.run,
      isQueryBoundP_map_iff]
    exact agreement_beacon_hash setup selected pairs publicKey challenge exposed owner oneTime query _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.kernel_beacon_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.kernel_beacon_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.agreement_beacon_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.agreement_beacon_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.receive_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.receive_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.driver_beacon_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.driver_beacon_hash
