-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFinishPrefix
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFinishAgreement
/-! The actual archival World Finish callback has two mandatory response transcript hashes and one optional first-record commitment hash. Agreement, local state updates, source sampling and installation add no shared hash. All source rejection paths remain. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
variable {n : Nat} {I KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (hide : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P →
    RegistrationNativeSecretWord.Key → Option (PqxdhRecordLiftInterface.Slot n))
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (hmac : PqxdhSecretInputKdf.HmacSha512)
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (wire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
local notation "actualOld" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon
  (n := n) (P := P) setup selected pairs publicKey challenge exposed
local notation "actualHandler" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler
  hide hmac actualOld setup wire index packet

/-- Actual Beacon agreement plus its single post-opening continuation has one shared hash, without any caller agreement or success premise. -/
theorem client_beacon_hash (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse) :
    HashBound (simulateQ actualHandler
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client authenticated))) 1 := by
  intro before
  rw [← QueryImpl.simulateQ_compose]
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client
  simp only [simulateQ_bind, StateT.run_bind]
  apply isQueryBoundP_bind (n := 0) (m := 1)
  · rw [← QueryImpl.simulateQ_compose]
    have same : ((actualHandler ∘ₛ
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner oneTime) ∘ₛ
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift) =
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler setup.source hmac
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld (actualOld owner oneTime)) := by
      funext query
      simp only [QueryImpl.apply_compose,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift,
        simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler]
    rw [same]
    exact driver_beacon_hash setup hmac selected pairs publicKey challenge exposed owner oneTime _ before
  · rintro ⟨result, after⟩ _
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.finish,
      QueryImpl.apply_compose, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler,
      StateT.run, isQueryBoundP_map_iff]
    exact post_tail_hash _ setup wire index owner _ _ _

/-- The actual complete archival World Finish callback has at most three shared hashes on every owner, response, agreement, opening and installation path. -/
theorem finish_hash :
    HashBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finish hide hmac actualOld
      setup wire index packet) 3 := by
  intro before
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finish
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  apply isQueryBoundP_bind (n := 2) (m := 1)
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler,
      StateT.run, isQueryBoundP_map_iff]
    exact prepare_tail_hash setup index packet _
  · rintro ⟨prepared, after⟩ _
    cases prepared with
    | finished result => trivial
    | authenticated owner oneTime authenticated =>
      exact client_beacon_hash hide setup hmac selected pairs publicKey challenge exposed wire index packet
        owner oneTime authenticated after

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.client_beacon_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.client_beacon_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.finish_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.finish_hash
