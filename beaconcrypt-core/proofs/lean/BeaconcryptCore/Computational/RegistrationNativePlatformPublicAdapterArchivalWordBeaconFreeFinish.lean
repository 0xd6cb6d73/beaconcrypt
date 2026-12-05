-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement
/-! Complete candidate-free corrected Beacon Finish preserves the actual moved phase, mandatory response authentication, logged agreement, first record and installation/abort branches in its real interpretation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (WordM frontend)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {I KemSK E P Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Env := RegistrationWorldAgreementCompiler.EnvState Auxiliary
abbrev Owners := RegistrationNativeBeaconFrontend.State source

noncomputable def choice (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    WordM (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (RustM (Option Pqxdh.Bytes)) :=
  match reply with
  | .fail error => frontend (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner (.fail error : RustM (Option Pqxdh.Bytes)))
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _)
  | .div => frontend (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner (.div : RustM (Option Pqxdh.Bytes)))
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _)
  | .ok (.Err (.Rejected _)) => frontend (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored index owner (.ok none : RustM (Option Pqxdh.Bytes)))
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner _)
  | .ok (.Err (.Aborted _)) => frontend (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner (.ok none : RustM (Option Pqxdh.Bytes)))
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _)
  | .ok (.Ok authenticated) => RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication
      setup wire index owner oneTime authenticated

/-- Every source authentication outcome has its same complete candidate-free AST branch and full real operational poststate. -/
theorem choice_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (owners : Owners (source := source)) (environment : Env (Auxiliary := Auxiliary))
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (((choice setup wire index owner oneTime reply).run owners).run environment)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.sourceChoice setup wire index owner oneTime reply).run owners).run environment)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  cases reply with
  | fail error | div =>
    exact RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend_source setup ambient selected pairs publicKey challenge candidate
      _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment before
  | ok result => cases result with
    | Err previous => cases previous with
      | Rejected _ =>
        exact RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend_source setup ambient selected pairs publicKey challenge candidate
          _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner _) owners environment before
      | Aborted _ =>
        exact RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend_source setup ambient selected pairs publicKey challenge candidate
          _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment before
    | Ok authenticated =>
      exact RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication_source setup ambient selected pairs publicKey challenge candidate
        wire index owner oneTime authenticated owners environment before

noncomputable def active (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    WordM (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (RustM (Option Pqxdh.Bytes)) := do
  let reply ← frontend (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted packet)
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet)
  choice setup wire index owner oneTime reply

private theorem active_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : Owners (source := source)) (environment : Env (Auxiliary := Auxiliary))
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (((active setup wire index owner oneTime pending aborted packet).run owners).run environment)).run before =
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
  simpa only [active, StateT.run_bind, simulateQ_bind, map_bind, choice_source] using same

noncomputable def finish (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    WordM (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (RustM (Option Pqxdh.Bytes)) := do
  let owners ← get
  match owners[index]? with
  | none => pure (.ok none)
  | some owner => match owner.phase with
    | .initSent pending oneTime => match pending.aborted_state with
      | .fail error => pure (.fail error)
      | .div => pure .div
      | .ok aborted => active setup wire index owner oneTime pending aborted packet
    | _ => pure (.ok none)

private theorem get_source : RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
    (get : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary (Owners (source := source))) =
    (get : RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E) (KemSK := KemSK)
      (Auxiliary := Auxiliary) (Owners (source := source))) := rfl

/-- The complete actual corrected Finish is the real interpretation of the candidate-free AST on every owner/phase/authentication/failure branch, retaining full owners/environment/native/private state. -/
theorem finish_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : Owners (source := source)) (environment : Env (Auxiliary := Auxiliary))
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (((finish setup wire index packet).run owners).run environment)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish setup wire index packet).run owners).run environment)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.source_factor]
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.factored, get_source, finish,
    StateT.run_bind, StateT.run_get, pure_bind]
  cases found : owners[index]? with
  | none =>
    simp only [map_pure, StateT.run_pure, simulateQ_pure]
    rfl
  | some owner =>
    cases phase : owner.phase with
    | fresh | freshWithCoins oneTime | established completed | aborted control =>
      simp only [phase, map_pure, StateT.run_pure, simulateQ_pure]
      rfl
    | initSent pending oneTime =>
      cases aborted : pending.aborted_state with
      | fail error | div =>
        simp only [phase, aborted, map_pure, StateT.run_pure, simulateQ_pure]
        rfl
      | ok control =>
        simp only [phase, aborted]
        exact active_source setup ambient selected pairs publicKey challenge candidate wire index owner oneTime pending control packet owners environment before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.choice_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.choice_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish_source
