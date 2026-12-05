-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconClientBody
/-! Literal Finish syntax performs preparation before delegating the actual saved owner and scalar to its agreement and post client. This finite factoring leaves all persistent effects in their original handlers. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool) (wire : RegistrationNativeWire.Wire)
variable (publicIndex : Nat) (packet : Option registration.ResponsePacket)

noncomputable def beaconFinishBodyH : BM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (Option Pqxdh.Bytes)) := do
  let prepared ← prepareFinishH cfg.setup publicIndex packet
  match prepared with
  | .finished reply => pure reply
  | .authenticated owner oneTime authenticated =>
      beaconClientBodyH cfg index exposed wire publicIndex owner oneTime authenticated

private noncomputable def clientHandlerH (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.Spec
      (BM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .inl query => beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime index query
  | .inr ready => beaconPostH cfg.setup wire publicIndex owner ready

private theorem finish_delegate (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse) :
    simulateQ (finishHandlerH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed wire index publicIndex packet)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client authenticated)) =
      beaconClientBodyH cfg index exposed wire publicIndex owner oneTime authenticated := by
  rw [← QueryImpl.simulateQ_compose]
  have handler :
      finishHandlerH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed wire index publicIndex packet ∘ₛ
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner oneTime =
      clientHandlerH cfg index exposed wire publicIndex owner oneTime := by
    funext query
    cases query <;> simp only [QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift,
      simulateQ_spec_query, finishHandlerH, clientHandlerH]
  rw [handler]
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client, simulateQ_bind]
  have driver : clientHandlerH cfg index exposed wire publicIndex owner oneTime ∘ₛ
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift =
      beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime index := by
    funext query
    simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift,
      simulateQ_spec_query, clientHandlerH]
  rw [← QueryImpl.simulateQ_compose, driver]
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.finish,
    simulateQ_spec_query, clientHandlerH, beaconClientBodyH]

theorem beacon_finish_body_actual :
    simulateQ (finishHandlerH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed wire index publicIndex packet)
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client =
      beaconFinishBodyH cfg index exposed wire publicIndex packet := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client,
    simulateQ_bind, simulateQ_spec_query]
  change (prepareFinishH (n := n) (source := source) (P := P) cfg.setup publicIndex packet >>= fun prepared =>
    simulateQ (finishHandlerH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed wire index publicIndex packet)
      (match prepared with
      | .finished reply => pure reply
      | .authenticated owner oneTime authenticated =>
          simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner oneTime)
            (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client authenticated))) = _
  unfold beaconFinishBodyH
  apply bind_congr
  intro prepared
  cases prepared with
  | finished reply => exact simulateQ_pure _ _
  | authenticated owner oneTime authenticated => exact finish_delegate cfg index exposed wire publicIndex packet owner oneTime authenticated

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconFinishBodyH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconFinishBodyH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_finish_body_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_finish_body_actual
