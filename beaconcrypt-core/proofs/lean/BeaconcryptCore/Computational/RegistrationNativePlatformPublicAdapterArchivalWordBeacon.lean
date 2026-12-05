-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAmbient
/-! The original outer Beacon frontend reads and commits the same complete Native state around the real Word Finish comparison. No extra source get/put is introduced and every mutable owner/environment/World effect is retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeacon
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordAmbient (ActualSpec sourceAmbient wordAmbient)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconAfterAuthentication (WordState ActualState Owners)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Env := RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State

def commit (body : (Value × Owners (source := source)) × Env) :
    OracleComp (Ambient (n := n) (source := source) (E := E)) Value := do
  let current ← (Ambient (n := n) (source := source) (E := E)).query (.inl .get)
  (Ambient (n := n) (source := source) (E := E)).query (.inl (.put
    {current with beacons := body.1.2, server := {current.server with world := (RegistrationWorldAgreementCompiler.join body.2 current.server.world.world.1)}}))
  pure body.1.1

/-- The original outer Beacon wrapper has exactly its existing opening get and final current get/commit, preserving all other current World effects while installing the actual body owners/environment. -/
theorem source_factor (work : RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source)
    (E := E) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) Value) :
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon work = (do
      let before ← sourceAmbient (n := n) (source := source) (E := E) (KemSK := KemSK) (.inl .get)
      let body ← (work.run before.beacons).run (RegistrationWorldAgreementCompiler.erase before.server.world)
      simulateQ sourceAmbient (commit body)) := by
  rfl

private noncomputable def suffix (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (opened : RegistrationNativeKemServerState.State n source)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) := do
  let finished ← RegistrationNativePlatformPublicAdapterArchivalWordBeaconFinish.word setup ambient selected pairs publicKey challenge candidate
    wire index packet opened.beacons (RegistrationWorldAgreementCompiler.erase opened.server.world) before
  (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
    (simulateQ wordAmbient (commit finished.1))).run finished.2

private theorem suffix_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (opened : RegistrationNativeKemServerState.State n source)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      suffix setup ambient selected pairs publicKey challenge candidate wire index packet opened before =
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (do
        let body ← ((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish setup wire index packet).run opened.beacons).run
          (RegistrationWorldAgreementCompiler.erase opened.server.world)
        simulateQ sourceAmbient (commit body))).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  have same := congrArg (fun work => work >>= fun finished =>
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (simulateQ sourceAmbient (commit finished.1))).run finished.2)
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFinish.word_source setup ambient selected pairs publicKey challenge candidate
      wire index packet opened.beacons (RegistrationWorldAgreementCompiler.erase opened.server.world) before)
  simp only [bind_map_left, Prod.map_def, id_eq] at same
  simpa only [suffix, map_bind, RegistrationNativePlatformPublicAdapterArchivalWordAmbient.program,
    simulateQ_bind, StateT.run_bind] using same

noncomputable def word (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) := do
  let opened ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
    (wordAmbient (.inl .get))).run before
  suffix setup ambient selected pairs publicKey challenge candidate wire index packet opened.1 opened.2

/-- The full original typed Beacon Finish, including its real outer native reads and final owner/environment commit, has the identical complete real Word/provider result and original private root trace. -/
theorem word_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      word setup ambient selected pairs publicKey challenge candidate wire index packet before =
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
        (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish setup wire index packet))).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  have same := congrArg (fun work => work >>= fun opened =>
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (do
        let body ← ((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish setup wire index packet).run opened.1.beacons).run
          (RegistrationWorldAgreementCompiler.erase opened.1.server.world)
        simulateQ sourceAmbient (commit body))).run opened.2)
    (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.query setup ambient selected pairs publicKey challenge candidate (.inl .get) before)
  simp only [bind_map_left, Prod.map_def, id_eq] at same
  simpa only [word, map_bind, suffix_source, source_factor, simulateQ_bind, StateT.run_bind] using same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeacon.source_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeacon.source_factor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeacon.word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeacon.word_source
