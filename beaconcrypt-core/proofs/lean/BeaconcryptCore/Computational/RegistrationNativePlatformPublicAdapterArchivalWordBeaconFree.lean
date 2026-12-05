-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish
/-! Complete typed Beacon Finish is a candidate-free OracleComp program, including original opening native read and final current-state commit. The full real source correspondence is constructed from the exact inner Finish and native/Current query laws. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordAmbient (ActualSpec WordSpec wordAmbient sourceAmbient)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

private noncomputable def suffix (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (opened : RegistrationNativeKemServerState.State n source) :
    OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (RustM (Option Pqxdh.Bytes)) := do
  let finished ← ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup wire index packet).run opened.beacons).run
    (RegistrationWorldAgreementCompiler.erase opened.server.world)
  simulateQ wordAmbient (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit finished)

private theorem suffix_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (opened : RegistrationNativeKemServerState.State n source)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (suffix setup wire index packet opened)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (do
          let body ← ((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish setup wire index packet).run opened.beacons).run
            (RegistrationWorldAgreementCompiler.erase opened.server.world)
          simulateQ sourceAmbient (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body))).run
            (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  have same := congrArg (fun work => work >>= fun finished =>
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (simulateQ sourceAmbient (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit finished.1))).run finished.2)
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish_source setup ambient selected pairs publicKey challenge candidate
      wire index packet opened.beacons (RegistrationWorldAgreementCompiler.erase opened.server.world) before)
  simp only [bind_map_left, Prod.map_def, id_eq] at same
  simpa only [suffix, simulateQ_bind, StateT.run_bind, map_bind,
    RegistrationNativePlatformPublicAdapterArchivalWordAmbient.program] using same

noncomputable def finish (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (RustM (Option Pqxdh.Bytes)) := do
  let opened ← wordAmbient (.inl .get)
  suffix setup wire index packet opened

/-- The complete actual typed Beacon Finish, including its original native get/body/get/put wrapper, is the real interpretation of a candidate-free AST with the entire operational and private poststate. -/
theorem finish_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (finish setup wire index packet)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
          (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish setup wire index packet))).run
            (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  have same := congrArg (fun work => work >>= fun opened =>
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (do
        let body ← ((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish setup wire index packet).run opened.1.beacons).run
          (RegistrationWorldAgreementCompiler.erase opened.1.server.world)
        simulateQ sourceAmbient (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body))).run opened.2)
    (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.query setup ambient selected pairs publicKey challenge candidate (.inl .get) before)
  simp only [bind_map_left, Prod.map_def, id_eq] at same
  simpa only [finish, simulateQ_bind, StateT.run_bind, map_bind, suffix_source,
    RegistrationNativePlatformPublicAdapterArchivalWordBeacon.source_factor] using same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish_source
