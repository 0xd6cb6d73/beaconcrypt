-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFinishPrefixCoins
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFinishPostCoins
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsDriverCoins
/-! The complete actual archival World Finish makes at most the original108-byte entry-output draw. Source response/opening and administrative installation add no Env coins; owner-local agreement uses retained scalars and the original functional decapsulation input. Every refusal path remains. -/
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

variable (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)

include functional in
private theorem beacon_entry_coins (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler setup.source hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld (actualOld owner oneTime)))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) 108 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission
  split
  · exact driver_beacon_coins setup selected pairs publicKey challenge exposed owner oneTime hmac functional 9 _ before
  · simp only [simulateQ_pure, StateT.run_pure]; trivial
  · simp only [simulateQ_pure, StateT.run_pure]; trivial

include functional in
/-- Actual Beacon agreement and its complete post continuation derive at most108 operational Env coins from the original functional-decapsulation input. -/
theorem client_beacon_coins (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((simulateQ actualHandler
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client authenticated))).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) 108 := by
  rw [← QueryImpl.simulateQ_compose]
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client
  simp only [simulateQ_bind, StateT.run_bind]
  rw [← Nat.add_zero 108]
  apply isQueryBoundP_bind (n := 108) (m := 0)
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
    exact beacon_entry_coins setup hmac selected pairs publicKey challenge exposed functional owner oneTime authenticated before
  · rintro ⟨result, after⟩ _
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.finish,
      QueryImpl.apply_compose, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler,
      StateT.run, isQueryBoundP_map_iff]
    exact post_tail_coins _ setup wire index owner _ _ _

include functional in
/-- The complete actual archival World Finish uses at most108 operational Env coins from the original entry-output miss sampler, retaining every owner, response, agreement, opening and installation outcome. -/
theorem finish_coins
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finish hide hmac actualOld
      setup wire index packet).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) 108 := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finish
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  rw [← Nat.zero_add 108]
  apply isQueryBoundP_bind (n := 0) (m := 108)
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler,
      StateT.run, isQueryBoundP_map_iff]
    exact prepare_tail_coins setup index packet _
  · rintro ⟨prepared, after⟩ _
    cases prepared with
    | finished result => trivial
    | authenticated owner oneTime authenticated =>
      exact client_beacon_coins hide setup hmac selected pairs publicKey challenge exposed wire index packet functional
        owner oneTime authenticated after

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.client_beacon_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.client_beacon_coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.finish_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.finish_coins
