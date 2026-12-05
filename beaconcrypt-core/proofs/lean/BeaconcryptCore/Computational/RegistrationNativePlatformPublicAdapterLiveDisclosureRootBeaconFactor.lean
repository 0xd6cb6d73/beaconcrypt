-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterSourceTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation
/-! The root-aware Beacon agreement retains its exact firstRecord Stage and mutable environment in an Env-only normal form. Removing only the private Stage log returns the root-aware base factor; comparison to the current source Stage tree is separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor
open BeaconcryptCore.Refinement
open RegistrationNativeBeaconFrontend (Owner Trusted)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterSourceTrace (Stage)
variable {n :Nat} {I KemSK E Auxiliary A B Log :Type} {base :OracleSpec I} {mlSource :RegistrationNativeMldsa.Source}
abbrev M (n :Nat) (KemSK Auxiliary Log :Type):=StateT (EnvState Auxiliary×List Log) (OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n:=n) (source:=mlSource) (E:=E) (KemSK:=KemSK)))
local notation "Lower"=>RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.Lower (n:=n) (source:=mlSource) (E:=E) (KemSK:=KemSK) (Auxiliary:=Auxiliary)
local notation "Native"=>RegistrationNativeExperiment.State n KemSK mlSource
variable (setup :PqxdhServerAuthExperiment.Setup base KemSK) (wire :RegistrationNativeWire.Wire) (note :Stage→Log)

def lift (work :Lower A) :M (mlSource:=mlSource) (E:=E) n KemSK Auxiliary Log A:=fun before=>
  (fun result=>(result.1,(result.2,before.2))) <$>work.run before.1

private theorem lift_erase (work :Lower A) (before :EnvState Auxiliary×List Log) :
    Prod.map id Prod.fst <$>(lift work).run before=work.run before.1 :=by
  simp only [lift,StateT.run,Functor.map_map,Prod.map,id_eq]
  exact id_map _

private theorem pure_erase (value :A) (before :EnvState Auxiliary×List Log) :
    Prod.map id Prod.fst <$>(pure value:M (mlSource:=mlSource) (E:=E) n KemSK Auxiliary Log A).run before=(pure value:Lower A).run before.1 :=by
  simp only [StateT.run_pure,map_pure]
  rfl

private theorem bind_erase (work :M (mlSource:=mlSource) (E:=E) n KemSK Auxiliary Log A) (baseWork :Lower A)
    (next :A→M (mlSource:=mlSource) (E:=E) n KemSK Auxiliary Log B) (baseNext :A→Lower B)
    (first :∀before,Prod.map id Prod.fst <$>work.run before=baseWork.run before.1)
    (later :∀value before,Prod.map id Prod.fst <$>(next value).run before=(baseNext value).run before.1)
    (before :EnvState Auxiliary×List Log) :
    Prod.map id Prod.fst <$>(work >>=next).run before=(baseWork >>=baseNext).run before.1 :=by
  rw [StateT.run_bind,map_bind,StateT.run_bind,←first before,bind_map_left]
  apply bind_congr
  rintro ⟨value,after⟩
  exact later value after

private theorem map_erase (observe :A→B) (work :M (mlSource:=mlSource) (E:=E) n KemSK Auxiliary Log A) (baseWork :Lower A)
    (same :∀before,Prod.map id Prod.fst <$>work.run before=baseWork.run before.1) (before :EnvState Auxiliary×List Log) :
    Prod.map id Prod.fst <$>(observe <$>work).run before=(observe <$>baseWork).run before.1 :=by
  have equation:=congrArg (fun tree=>(fun result=>(observe result.1,result.2)) <$>tree) (same before)
  simpa only [StateT.run_map,Functor.map_map,Prod.map,id_eq] using equation

noncomputable def firstRecord (initial :registration.BeaconInitialKdf) :M (mlSource:=mlSource) (E:=E) n KemSK Auxiliary Log (RustM RegistrationBeaconRecordExecutor.Result):=
  fun before=>do
    let result←(simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.record (n:=n) (source:=mlSource) (E:=E) (Auxiliary:=Auxiliary) setup wire) (RegistrationBeaconRecordExecutor.fromInitial initial)).run before.1
    pure (result.1,(result.2,before.2++[note (.beaconFirstRecord initial result.1)]))

theorem first_erase (initial :registration.BeaconInitialKdf) (before :EnvState Auxiliary×List Log) :
    Prod.map id Prod.fst <$>(firstRecord (E:=E) (mlSource:=mlSource) (n:=n) setup wire note initial).run before=
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.record (n:=n) (source:=mlSource) (E:=E) (Auxiliary:=Auxiliary) setup wire) (RegistrationBeaconRecordExecutor.fromInitial initial)).run before.1 :=by
  simp only [firstRecord,StateT.run,bind_pure_comp,Functor.map_map,Prod.map,id_eq]
  exact id_map _

noncomputable def afterAgreementBase (result :RustM agreement.AgreementEffect) :Lower (RustM (Option registration.CompletedBeacon)):=
  match result with
  | .fail error=>pure (.fail error)
  | .div=>pure .div
  | .ok (.BeaconComplete agreed)=>RegistrationNativeFinishFactor.collapse <$>
    simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.record (n:=n) (source:=mlSource) (E:=E) (Auxiliary:=Auxiliary) setup wire) (RegistrationBeaconRecordExecutor.begin agreed)
  | .ok _=>pure (.ok none)

noncomputable def afterAgreement (result :RustM agreement.AgreementEffect) :M (mlSource:=mlSource) (E:=E) n KemSK Auxiliary Log (RustM (Option registration.CompletedBeacon)):=
  match result with
  | .fail error=>pure (.fail error)
  | .div=>pure .div
  | .ok (.BeaconComplete agreed)=>
    match registration.begin_beacon_completion agreed with
    | .ok initial=>RegistrationNativeFinishFactor.collapse <$>firstRecord (E:=E) (mlSource:=mlSource) setup wire note initial
    | .fail error=>pure (.fail error)
    | .div=>pure .div
  | .ok _=>pure (.ok none)

theorem agreement_erase (result :RustM agreement.AgreementEffect) (before :EnvState Auxiliary×List Log) :
    Prod.map id Prod.fst <$>(afterAgreement (E:=E) (mlSource:=mlSource) (n:=n) setup wire note result).run before=
      (afterAgreementBase (E:=E) (mlSource:=mlSource) setup wire result).run before.1 :=by
  cases result with
  | fail error | div=>exact pure_erase _ before
  | ok effect=>cases effect with
    | BeaconComplete agreed=>
      unfold afterAgreement afterAgreementBase RegistrationBeaconRecordExecutor.begin RegistrationBeaconRecordExecutor.continueWith
      cases started:registration.begin_beacon_completion agreed with
      | ok initial=>
        simp only [started]
        exact map_erase RegistrationNativeFinishFactor.collapse _ _ (first_erase setup wire note initial) before
      | fail error | div=>simp only [started,simulateQ_pure,StateT.run_pure,map_pure,RegistrationNativeFinishFactor.collapse];rfl
    | _=>exact pure_erase _ before

noncomputable def acceptedBase (owner :Owner mlSource) (scalar :PqxdhJointGapDh.ScalarBytes) (authenticated :registration.AuthenticatedResponse) :
    Lower (RustM (Option registration.CompletedBeacon)) :=do
  let agreed←simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.agreement (n:=n) (source:=mlSource) (E:=E) (Auxiliary:=Auxiliary) setup owner scalar) (RegistrationAgreementExecutor.beacon authenticated)
  afterAgreementBase (E:=E) (mlSource:=mlSource) setup wire agreed

noncomputable def accepted (owner :Owner mlSource) (scalar :PqxdhJointGapDh.ScalarBytes) (authenticated :registration.AuthenticatedResponse) :
    M (mlSource:=mlSource) (E:=E) n KemSK Auxiliary Log (RustM (Option registration.CompletedBeacon)) :=do
  let agreed←lift (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.agreement (n:=n) (source:=mlSource) (E:=E) (Auxiliary:=Auxiliary) setup owner scalar) (RegistrationAgreementExecutor.beacon authenticated))
  afterAgreement (E:=E) (mlSource:=mlSource) setup wire note agreed

theorem accepted_erase (owner :Owner mlSource) (scalar :PqxdhJointGapDh.ScalarBytes) (authenticated :registration.AuthenticatedResponse)
    (before :EnvState Auxiliary×List Log) :
    Prod.map id Prod.fst <$>(accepted (E:=E) (mlSource:=mlSource) (n:=n) setup wire note owner scalar authenticated).run before=
      (acceptedBase (E:=E) (mlSource:=mlSource) setup wire owner scalar authenticated).run before.1 :=
  bind_erase _ _ _ _ (lift_erase _) (agreement_erase setup wire note) before

noncomputable def afterAuthenticationBase (owner :Owner mlSource) (scalar :PqxdhJointGapDh.ScalarBytes)
    (reply :RustM RegistrationResponseExecutor.ResponseResult) :Lower (RustM RegistrationNativeFinishFactor.Ending):=
  match reply with
  | .fail error=>pure (.fail error)
  | .div=>pure .div
  | .ok (.Err (.Rejected _))=>pure (.ok .rejected)
  | .ok (.Err (.Aborted _))=>pure (.ok (.finished none))
  | .ok (.Ok authenticated)=>RegistrationNativeFinishFactor.Ending.ofResult <$> acceptedBase (E:=E) (mlSource:=mlSource) setup wire owner scalar authenticated

noncomputable def afterAuthentication (owner :Owner mlSource) (scalar :PqxdhJointGapDh.ScalarBytes)
    (reply :RustM RegistrationResponseExecutor.ResponseResult) :M (mlSource:=mlSource) (E:=E) n KemSK Auxiliary Log (RustM RegistrationNativeFinishFactor.Ending):=
  match reply with
  | .fail error=>pure (.fail error)
  | .div=>pure .div
  | .ok (.Err (.Rejected _))=>pure (.ok .rejected)
  | .ok (.Err (.Aborted _))=>pure (.ok (.finished none))
  | .ok (.Ok authenticated)=>RegistrationNativeFinishFactor.Ending.ofResult <$> accepted (E:=E) (mlSource:=mlSource) setup wire note owner scalar authenticated

theorem authentication_erase (owner :Owner mlSource) (scalar :PqxdhJointGapDh.ScalarBytes)
    (reply :RustM RegistrationResponseExecutor.ResponseResult) (before :EnvState Auxiliary×List Log) :
    Prod.map id Prod.fst <$>(afterAuthentication (E:=E) (mlSource:=mlSource) (n:=n) setup wire note owner scalar reply).run before=
      (afterAuthenticationBase (E:=E) (mlSource:=mlSource) setup wire owner scalar reply).run before.1 :=by
  cases reply with
  | fail error | div=>exact pure_erase _ before
  | ok result=>cases result with
    | Err control=>cases control <;>exact pure_erase _ before
    | Ok authenticated=>exact map_erase _ _ _ (accepted_erase setup wire note owner scalar authenticated) before

noncomputable def bodyBase (pending :registration.BeaconPending) (packet :core.option.Option registration.ResponsePacket)
    (owner :Owner mlSource) (scalar :PqxdhJointGapDh.ScalarBytes) :Lower (RustM RegistrationNativeFinishFactor.Ending):=do
  let reply←simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.authentication (n:=n) (source:=mlSource) (E:=E) (Auxiliary:=Auxiliary) setup)
    (RegistrationResponseExecutor.begin pending packet)
  afterAuthenticationBase (E:=E) (mlSource:=mlSource) setup wire owner scalar reply

noncomputable def body (pending :registration.BeaconPending) (packet :core.option.Option registration.ResponsePacket)
    (owner :Owner mlSource) (scalar :PqxdhJointGapDh.ScalarBytes) :M (mlSource:=mlSource) (E:=E) n KemSK Auxiliary Log (RustM RegistrationNativeFinishFactor.Ending) :=do
  let reply←lift (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.authentication (n:=n) (source:=mlSource) (E:=E) (Auxiliary:=Auxiliary) setup)
    (RegistrationResponseExecutor.begin pending packet))
  afterAuthentication (E:=E) (mlSource:=mlSource) setup wire note owner scalar reply

theorem body_erase (pending :registration.BeaconPending) (packet :core.option.Option registration.ResponsePacket)
    (owner :Owner mlSource) (scalar :PqxdhJointGapDh.ScalarBytes) (before :EnvState Auxiliary×List Log) :
    Prod.map id Prod.fst <$>(body (E:=E) (mlSource:=mlSource) (n:=n) setup wire note pending packet owner scalar).run before=
      (bodyBase (E:=E) (mlSource:=mlSource) setup wire pending packet owner scalar).run before.1 :=
  bind_erase _ _ _ _ (lift_erase _) (authentication_erase setup wire note owner scalar) before


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.first_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.first_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.agreement_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.agreement_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.accepted_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.accepted_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.authentication_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.authentication_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body_erase
