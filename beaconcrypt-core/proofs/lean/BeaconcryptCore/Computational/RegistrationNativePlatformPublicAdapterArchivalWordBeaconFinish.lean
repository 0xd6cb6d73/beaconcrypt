-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix
/-! The complete corrected Beacon Finish has a real Word/provider interpretation, retaining the moved source phase, mandatory authentication, actual agreement, first-record/open/install/abort and complete source/private state. The cryptographic family interpretation and whole frontend compiler remain separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFinish
open PqxdhKemIndCca
open RegistrationNativeBeaconFrontend (M Owner)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconAfterAuthentication (WordState ActualState Env Owners)
variable {n : Nat} {I KemSK E P Auxiliary Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

private noncomputable def literal (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (work : M n KemSK source Auxiliary Value) (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (owners : Owners (source := source)) (environment : Env (Auxiliary := Auxiliary))
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :=
  (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
    (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend work quiet).run owners).run environment)).run before

noncomputable def choice (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (owners : Owners (source := source)) (environment : Env (Auxiliary := Auxiliary))
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :=
  match reply with
  | .fail error => literal setup ambient selected pairs publicKey challenge candidate
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner (.fail error : RustM (Option Pqxdh.Bytes)))
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment before
  | .div => literal setup ambient selected pairs publicKey challenge candidate
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner (.div : RustM (Option Pqxdh.Bytes)))
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment before
  | .ok (.Err (.Rejected _)) => literal setup ambient selected pairs publicKey challenge candidate
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored index owner (.ok none : RustM (Option Pqxdh.Bytes)))
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner _) owners environment before
  | .ok (.Err (.Aborted _)) => literal setup ambient selected pairs publicKey challenge candidate
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner (.ok none : RustM (Option Pqxdh.Bytes)))
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment before
  | .ok (.Ok accepted) => RegistrationNativePlatformPublicAdapterArchivalWordBeaconAfterAuthentication.word setup ambient
      selected pairs publicKey challenge candidate wire index owner oneTime accepted owners environment before

/-- Every actual authentication outcome chooses its same failed/aborted or complete post-authentication source continuation, retaining all mutable state and root occurrences. -/
theorem choice_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (owners : Owners (source := source)) (environment : Env (Auxiliary := Auxiliary))
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      choice setup ambient selected pairs publicKey challenge candidate wire index owner oneTime reply owners environment before =
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.sourceChoice setup wire index owner oneTime reply).run owners).run environment)).run
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  cases reply with
  | fail error | div =>
    exact RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend_source setup ambient selected pairs publicKey challenge candidate
      _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment before
  | ok result =>
    cases result with
    | Err failure => cases failure with
      | Rejected _ =>
        exact RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend_source setup ambient selected pairs publicKey challenge candidate
          _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner _) owners environment before
      | Aborted _ =>
        exact RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend_source setup ambient selected pairs publicKey challenge candidate
          _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment before
    | Ok accepted =>
      exact RegistrationNativePlatformPublicAdapterArchivalWordBeaconAfterAuthentication.word_source setup ambient selected pairs publicKey challenge candidate
        wire index owner oneTime accepted owners environment before

private noncomputable def active (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : Owners (source := source)) (environment : Env (Auxiliary := Auxiliary))
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) := do
  let checked ← literal setup ambient selected pairs publicKey challenge candidate
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted packet)
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet) owners environment before
  choice setup ambient selected pairs publicKey challenge candidate wire index owner oneTime checked.1.1.1 checked.1.1.2 checked.1.2 checked.2

private theorem active_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : Owners (source := source)) (environment : Env (Auxiliary := Auxiliary))
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      active setup ambient selected pairs publicKey challenge candidate wire index owner oneTime pending aborted packet owners environment before =
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (((do
        let reply ← RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
          (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted packet)
        RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.sourceChoice setup wire index owner oneTime reply).run owners).run environment)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  have same := congrArg (fun work => work >>= fun checked =>
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.sourceChoice setup wire index owner oneTime checked.1.1.1).run checked.1.1.2).run checked.1.2)).run checked.2)
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend_source setup ambient selected pairs publicKey challenge candidate
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted packet)
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet) owners environment before)
  simp only [bind_map_left, Prod.map_def, id_eq] at same
  simpa only [active, literal, map_bind, choice_source, simulateQ_bind, StateT.run_bind] using same

noncomputable def word (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : Owners (source := source)) (environment : Env (Auxiliary := Auxiliary))
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ProbComp (((RustM (Option Pqxdh.Bytes) × Owners (source := source)) × Env (Auxiliary := Auxiliary)) × WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :=
  match owners[index]? with
  | none => pure (((.ok none, owners), environment), before)
  | some owner => match owner.phase with
    | .initSent pending oneTime => match pending.aborted_state with
      | .fail error => pure (((.fail error, owners), environment), before)
      | .div => pure (((.div, owners), environment), before)
      | .ok aborted => active setup ambient selected pairs publicKey challenge candidate wire index owner oneTime pending aborted packet owners environment before
    | _ => pure (((.ok none, owners), environment), before)

private theorem get_source : RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
    (get : M n KemSK source Auxiliary (Owners (source := source))) =
    (get : RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E) (KemSK := KemSK)
      (Auxiliary := Auxiliary) (Owners (source := source))) := rfl

/-- The complete corrected original Finish callback, including moved-state consumption, mandatory authentication, agreement, first-record/open/install and all errors, has the same full real Word/provider execution and private original root trace. -/
theorem word_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : Owners (source := source)) (environment : Env (Auxiliary := Auxiliary))
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      word setup ambient selected pairs publicKey challenge candidate wire index packet owners environment before =
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish setup wire index packet).run owners).run environment)).run
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.source_factor]
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.factored, get_source,
    StateT.run_bind, StateT.run_get, pure_bind]
  cases found : owners[index]? with
  | none =>
    simp only [word, found, map_pure, StateT.run_pure, simulateQ_pure]
    rfl
  | some owner =>
    cases phase : owner.phase with
    | fresh | freshWithCoins oneTime | established completed | aborted control =>
      simp only [word, found, phase, map_pure, StateT.run_pure, simulateQ_pure]
      rfl
    | initSent pending oneTime =>
      cases aborted : pending.aborted_state with
      | fail error | div =>
        simp only [word, found, phase, aborted, map_pure, StateT.run_pure, simulateQ_pure]
        rfl
      | ok control =>
        simp only [word, found, phase, aborted]
        exact active_source setup ambient selected pairs publicKey challenge candidate wire index owner oneTime pending control packet owners environment before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFinish.choice_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFinish.choice_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFinish.word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFinish.word_source
