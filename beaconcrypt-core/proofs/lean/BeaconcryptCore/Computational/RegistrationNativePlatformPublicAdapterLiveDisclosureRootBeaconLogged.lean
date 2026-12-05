-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFinishLoggedFactor
/-! The corrected root-aware Beacon controller retains the actual first-record descriptor as private analysis metadata. Erasing that metadata returns the literal existing root-aware controller with all actual owner/environment state and every refusal unchanged. Its source-tape comparison is composed separately. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged
open PqxdhServerAuthExperiment (Setup)
open RegistrationNativeBeaconFrontend (Owner)
open RegistrationNativePlatformPublicAdapterSourceTrace (Stage)
variable {n : Nat} {I KemSK E Auxiliary A B Log : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Base" => RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)
abbrev M (A : Type) := StateT (List Log)
  (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)) A
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire) (note : Stage → Log)

private theorem lift_erase (work : Base A) (past : List Log) :
    Prod.fst <$> (StateT.lift work : M (Log := Log) A).run past = work := by
  simp only [StateT.run_lift, bind_pure_comp, Functor.map_map]
  exact id_map _

noncomputable def firstRecord (initial : registration.BeaconInitialKdf) : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (Log := Log) (RustM RegistrationBeaconRecordExecutor.Result) :=
  fun past => (fun reply => (reply, past ++ [note (.beaconFirstRecord initial reply)])) <$>
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
      (simulateQ (RegistrationNativeBeaconFrontend.record setup wire) (RegistrationBeaconRecordExecutor.fromInitial initial))

/-- The exact root-aware first-record operation retains all replies and states when only its private Stage note is removed. -/
theorem first_erase (initial : registration.BeaconInitialKdf) (past : List Log) :
    Prod.fst <$> (firstRecord (n := n) (source := source) (E := E) (Auxiliary := Auxiliary) setup wire note initial).run past =
      RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
        (simulateQ (RegistrationNativeBeaconFrontend.record setup wire) (RegistrationBeaconRecordExecutor.fromInitial initial)) := by
  simp only [firstRecord, StateT.run, Functor.map_map]
  exact id_map _

noncomputable def record (agreed : agreement.BeaconAgreement) : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (Log := Log) (RustM RegistrationBeaconRecordExecutor.Result) :=
  match registration.begin_beacon_completion agreed with
  | .ok initial => firstRecord setup wire note initial
  | .fail error => pure (.fail error)
  | .div => pure .div

/-- First-record observation retains initializer failure and divergence before any Stage exists. -/
theorem record_erase (agreed : agreement.BeaconAgreement) (past : List Log) :
    Prod.fst <$> (record (n := n) (source := source) (E := E) (Auxiliary := Auxiliary) setup wire note agreed).run past =
      RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
        (simulateQ (RegistrationNativeBeaconFrontend.record setup wire) (RegistrationBeaconRecordExecutor.begin agreed)) := by
  unfold record RegistrationBeaconRecordExecutor.begin RegistrationBeaconRecordExecutor.continueWith
  cases registration.begin_beacon_completion agreed with
  | ok initial => exact first_erase setup wire note initial past
  | fail error | div => rfl

private theorem bind_erase (work : M (Log := Log) (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) A)
    (original : Base A) (next : A → M (Log := Log) (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) B)
    (later : A → Base B) (first : ∀ past, Prod.fst <$> work.run past = original)
    (rest : ∀ value past, Prod.fst <$> (next value).run past = later value) (past : List Log) :
    Prod.fst <$> (work >>= next).run past = (original >>= later) := by
  simp only [StateT.run_bind, map_bind, rest]
  have law := congrArg (fun operation => operation >>= later) (first past)
  simpa only [bind_map_left] using law

private theorem pure_erase (value : A) (past : List Log) :
    Prod.fst <$> (pure value : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (Log := Log) A).run past = pure value := by
  simp only [StateT.run_pure, map_pure]

private theorem seq_pure_erase (work : Base A) (value : B) (past : List Log) :
    Prod.fst <$> (StateT.lift work *> pure value : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (Log := Log) B).run past = work *> pure value := by
  simp only [seqRight_eq_bind]
  exact bind_erase _ _ _ _ (lift_erase work) (fun _ => pure_erase value) past

noncomputable def afterAuthentication (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (accepted : registration.AuthenticatedResponse) : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (Log := Log) (RustM (Option Pqxdh.Bytes)) := do
  let agreed ← StateT.lift (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement setup owner oneTime)
    (RegistrationAgreementExecutor.beacon accepted))
  match agreed with
  | .fail error => StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (RegistrationNativeBeaconFrontend.abort owner)) *> pure (.fail error)
  | .div => StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (RegistrationNativeBeaconFrontend.abort owner)) *> pure .div
  | .ok (.BeaconComplete completed) => do
    let opened ← record setup wire note completed
    match opened with
    | .fail error => StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (RegistrationNativeBeaconFrontend.abort owner)) *> pure (.fail error)
    | .div => StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (RegistrationNativeBeaconFrontend.abort owner)) *> pure .div
    | .ok (.Err _) => StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (RegistrationNativeBeaconFrontend.abort owner)) *> pure (.ok none)
    | .ok (.Ok established) => StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
      (RegistrationNativePlatformBeaconFinish.install index owner established))
  | .ok _ => StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (RegistrationNativeBeaconFrontend.abort owner)) *> pure (.ok none)

/-- Recording the reached first-record Stage retains the complete original root-aware corrected authentication continuation. -/
theorem after_erase (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (accepted : registration.AuthenticatedResponse) (past : List Log) :
    Prod.fst <$> (afterAuthentication (n := n) (E := E) (Auxiliary := Auxiliary) setup wire note index owner oneTime accepted).run past =
      RegistrationNativePlatformPublicAdapterArchivalRootBeacon.afterAuthentication (n := n) (E := E) (Auxiliary := Auxiliary) setup wire index owner oneTime accepted := by
  unfold afterAuthentication RegistrationNativePlatformPublicAdapterArchivalRootBeacon.afterAuthentication
  apply bind_erase _ _ _ _ (lift_erase _) _ past
  intro agreed current
  cases agreed with
  | fail error | div => exact seq_pure_erase _ _ current
  | ok outcome =>
    cases outcome with
    | BeaconComplete completed =>
      apply bind_erase _ _ _ _ (record_erase setup wire note completed) _ current
      intro opened later
      cases opened with
      | fail error | div => exact seq_pure_erase _ _ later
      | ok result => cases result with
        | Err error => exact seq_pure_erase _ _ later
        | Ok established => exact lift_erase _ later
    | _ => exact seq_pure_erase _ _ current

noncomputable def finish (index : Nat) (packet : Option registration.ResponsePacket) :
    M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (Log := Log) (RustM (Option Pqxdh.Bytes)) := do
  let owners ← StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
    (get : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary (RegistrationNativeBeaconFrontend.State source)))
  match owners[index]? with
  | none => pure (.ok none)
  | some owner => match owner.phase with
    | .initSent pending oneTime => do
      match pending.aborted_state with
      | .fail error => pure (.fail error)
      | .div => pure .div
      | .ok aborted => do
        StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
          (RegistrationNativeBeaconFrontend.updatePhase index (.aborted aborted)))
        let authenticated ← StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
          (simulateQ (RegistrationNativeBeaconFrontend.authentication setup source)
            (RegistrationResponseExecutor.begin pending (match packet with | none => .None | some value => .Some value))))
        match authenticated with
        | .fail error => StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (RegistrationNativeBeaconFrontend.abort owner)) *> pure (.fail error)
        | .div => StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (RegistrationNativeBeaconFrontend.abort owner)) *> pure .div
        | .ok (.Err (.Rejected _)) => StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (RegistrationNativeBeaconFrontend.updatePhase index (.initSent pending oneTime))) *> pure (.ok none)
        | .ok (.Err (.Aborted _)) => StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (RegistrationNativeBeaconFrontend.abort owner)) *> pure (.ok none)
        | .ok (.Ok accepted) => afterAuthentication setup wire note index owner oneTime accepted
    | _ => pure (.ok none)

/-- The complete corrected root-aware Finish, including moved InitSent and every refusal, is unchanged by private birth observation. -/
theorem finish_erase (index : Nat) (packet : Option registration.ResponsePacket) (past : List Log) :
    Prod.fst <$> (finish (n := n) (source := source) (E := E) (Auxiliary := Auxiliary) setup wire note index packet).run past =
      RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish (n := n) (source := source) (E := E) (Auxiliary := Auxiliary) setup wire index packet := by
  unfold finish RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish
  apply bind_erase _ _ _ _ (lift_erase _) _ past
  intro owners current
  cases selected : owners[index]? with
  | none => exact pure_erase _ current
  | some owner =>
    dsimp only
    cases phase : owner.phase with
    | fresh | freshWithCoins oneTime | established completed | aborted control => exact pure_erase _ current
    | initSent pending oneTime =>
      dsimp only
      cases aborted : pending.aborted_state with
      | fail error | div => exact pure_erase _ current
      | ok control =>
        dsimp only
        apply bind_erase _ _ _ _ (lift_erase _) _ current
        intro _ updated
        apply bind_erase _ _ _ _ (lift_erase _) _ updated
        intro authenticated checked
        cases authenticated with
        | fail error | div => exact seq_pure_erase _ _ checked
        | ok outcome => cases outcome with
          | Err control => cases control <;> exact seq_pure_erase _ _ checked
          | Ok accepted => exact after_erase setup wire note index owner oneTime accepted checked

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.first_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.first_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.record_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.record_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.after_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.after_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.finish_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.finish_erase
