-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFinishPrefixAdmin
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFinishPostAdmin
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFinishAgreement
/-! The actual Beacon agreement driver emits only source coins and local work, hence no administrative capability. Complete Finish keeps its possible rejected-response abort and the complete post-installation continuation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env coins)
variable {n : Nat} {I KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
private def AdminBound {S X : Type} (work : StateT S (Env n) X) (cap : Nat) : Prop :=
  ∀ before, (work.run before).IsQueryBoundP (fun query => PqxdhRecordLiftInterface.effectKind query = .administrative) cap
private theorem coins_admin {X : Type} (work : ProbComp X) :
    (coins (n := n) work).IsQueryBoundP (fun query => PqxdhRecordLiftInterface.effectKind query = .administrative) 0 := by
  unfold coins
  exact RawCtxSourceOpen.simulate_bound RegistrationWorldCoinCompiler.envCoin (fun _ => False) _ work 0
    (isQueryBoundP_false work 0) (fun query => by
      simp [RegistrationWorldCoinCompiler.envCoin, isQueryBoundP_query_iff, PqxdhRecordLiftInterface.effectKind])
private theorem simulate_admin_zero {K S X : Type} {spec : OracleSpec K}
    (impl : QueryImpl spec (StateT S (Env n))) (work : OracleComp spec X)
    (step : ∀ query, AdminBound (impl query) 0) : AdminBound (simulateQ impl work) 0 := by
  intro before
  exact (isQueryBoundP_false work 0).simulateQ_run_of_step
    (fun _ impossible => impossible.elim) (fun query _ current => step query current) before

/-- Every actual Beacon agreement primitive is pure or source coins, regardless of provider routing or optional primitive failure. -/
private theorem kernel_beacon_admin (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain) :
    AdminBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon
      (n := n) (P := P) setup selected pairs publicKey challenge exposed owner oneTime query) 0 := by
  intro before
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon
  split
  · simp only [StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff]
    exact coins_admin _
  · split
    · exact coins_admin _
    · simp only [StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff]
      exact coins_admin _
  · exact coins_admin _
  · trivial

/-- Every actual Beacon agreement query changes only its local journal and uses administrative-free source primitives. -/
private theorem agreement_beacon_admin (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain) :
    AdminBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon
      (n := n) (P := P) setup selected pairs publicKey challenge exposed owner oneTime query) 0 := by
  intro before
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon
  exact simulate_admin_zero _ _
    (kernel_beacon_admin (P := P) setup selected pairs publicKey challenge exposed owner oneTime) _

/-- Actual entry refusal, cache hit and full-output miss sampling add no administrative request. -/
private theorem receive_admin (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain) :
    AdminBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive
      (n := n) (mlSource := source) (KemSK := KemSK) (P := P) kdf hmac selected) 0 := by
  intro before
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive
  dsimp only [StateT.run]
  split
  · split
    · trivial
    · simpa only [isQueryBoundP_map_iff] using coins_admin (n := n) _
  · trivial

/-- Every actual Beacon agreement driver program has zero administrative requests, including entry misses and all early-provider source effects. -/
private theorem driver_beacon_admin {X : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec X) :
    AdminBound (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler setup.source hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon
          (n := n) (P := P) setup selected pairs publicKey challenge exposed owner oneTime))) work) 0 := by
  apply simulate_admin_zero
  intro query
  cases query with
  | inl selected => exact receive_admin setup.source hmac selected
  | inr query =>
    intro before
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld, StateT.run,
      isQueryBoundP_map_iff]
    exact agreement_beacon_admin setup selected pairs publicKey challenge exposed owner oneTime query _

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

/-- Actual Beacon agreement and its complete post continuation have at most two administrative World requests, with the source driver counted internally. -/
theorem client_beacon_admin (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((simulateQ actualHandler
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client authenticated))).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .administrative) 2 := by
  rw [← QueryImpl.simulateQ_compose]
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client
  simp only [simulateQ_bind, StateT.run_bind]
  apply isQueryBoundP_bind (n := 0) (m := 2)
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
    exact driver_beacon_admin setup hmac selected pairs publicKey challenge exposed owner oneTime _ before
  · rintro ⟨result, after⟩ _
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.finish,
      QueryImpl.apply_compose, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler,
      StateT.run, isQueryBoundP_map_iff]
    exact post_tail_admin _ setup wire index owner _ _ _

/-- The complete actual archival World Finish has a conservative three-request administrative allowance from its actual preparation and post continuations, retaining every owner, response, agreement, opening and installation outcome. -/
theorem finish_admin
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finish hide hmac actualOld
      setup wire index packet).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .administrative) 3 := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finish
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  apply isQueryBoundP_bind (n := 1) (m := 2)
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler,
      StateT.run, isQueryBoundP_map_iff]
    exact prepare_tail_admin setup index packet _
  · rintro ⟨prepared, after⟩ _
    cases prepared with
    | finished result => trivial
    | authenticated owner oneTime authenticated =>
      exact client_beacon_admin hide setup hmac selected pairs publicKey challenge exposed wire index packet
        owner oneTime authenticated after

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.client_beacon_admin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.client_beacon_admin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.finish_admin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.finish_admin
