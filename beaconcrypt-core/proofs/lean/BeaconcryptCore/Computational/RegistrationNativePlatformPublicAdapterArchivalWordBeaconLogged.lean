-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider
/-! The actual Beacon request journal is retained through the Word/provider coupling. Only root-input suffixes are evaluated; the original journal records no root preimage, so every literal request log is preserved. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconLogged
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {I KemSK E P Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Env := RegistrationWorldAgreementCompiler.EnvState Auxiliary
abbrev WordState := RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
abbrev ActualState := RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualState
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)

noncomputable def actual (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) : QueryImpl RegistrationAgreementExecutor.Spec
      (StateT (Env (Auxiliary := Auxiliary)) (StateT (ActualState (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp)) := fun request => do
  modify fun env => {env with requests := env.requests ++ RegistrationWorldAgreement.recorded request}
  StateT.lift (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual setup
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.other setup ambient owner oneTime)
    selected pairs publicKey challenge candidate)
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualBeacon (some owner.kemHandle) request))

noncomputable def symbolic (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec
      (StateT (Env (Auxiliary := Auxiliary)) (StateT (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp)) := fun request => do
  modify fun env => {env with requests := env.requests ++ RegistrationWorldAgreement.recorded request.1}
  StateT.lift (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic setup
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.other setup ambient owner oneTime)
    selected pairs publicKey challenge candidate)
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) request))

def project (hmac : PqxdhSecretInputKdf.HmacSha512) (candidate : MlKemSharedSecret)
    (before : Env (Auxiliary := Auxiliary) × WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Env (Auxiliary := Auxiliary) × ActualState (n := n) (source := source) (P := P) (KemSK := KemSK) :=
  (before.1, RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project hmac candidate before.2)

private theorem recorded (candidate : MlKemSharedSecret) (request : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) :
    RegistrationWorldAgreement.recorded (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evalQuery candidate request) =
      RegistrationWorldAgreement.recorded request.1 := by
  rcases request with ⟨request, word⟩
  cases request <;> rfl

/-- The concrete logged Beacon primitive preserves the exact original request journal, native/platform/private state, evaluated reply and pre-clear root occurrences. -/
theorem coupled (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.QueryCoupling candidate (project setup.hmac candidate (Auxiliary := Auxiliary))
      (actual setup ambient selected pairs publicKey challenge candidate owner oneTime).flattenStateT
      (symbolic setup ambient selected pairs publicKey challenge candidate owner oneTime).flattenStateT := by
  rintro request ⟨environment, before⟩
  have same := congrArg (Functor.map (fun result => (result.1,
    ({environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded request.1}, result.2))))
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBeacon.beacon_coupled setup
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.other setup ambient owner oneTime)
        selected pairs publicKey challenge candidate (some owner.kemHandle) request before)
  simpa only [QueryImpl.flattenStateT, StateT.run_mk, actual, symbolic, StateT.run_bind,
    StateT.run_modify, StateT.run_lift, StateT.run_map, pure_bind, bind_pure_comp, Functor.map_map,
    project, recorded, QueryImpl.compose, Prod.map_def, id_eq] using same

private theorem updateEnv (change : Env (Auxiliary := Auxiliary) → Env (Auxiliary := Auxiliary)) :
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
      (RegistrationNativeBeaconFrontend.updateEnv change : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Unit) =
      (StateT.lift (modify change) : RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Unit) := rfl

/-- The original source request journal and agreement callback run through the locally built concrete provider while retaining the entire owner/environment/native/private result. -/
theorem source_query (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (request : RegistrationAgreementExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env (Auxiliary := Auxiliary))
    (before : ActualState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement setup owner oneTime request).run owners).run environment)).run before =
      (fun result => (((result.1, owners), result.2.1), result.2.2)) <$>
        ((actual setup ambient selected pairs publicKey challenge candidate owner oneTime).flattenStateT request).run (environment, before) := by
  have core := RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.agreementCore_program setup ambient
    selected pairs publicKey challenge candidate owner oneTime (RegistrationAgreementExecutor.Spec.query request) owners
      {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded request} before
  simp only [simulateQ_spec_query] at core
  simpa only [RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement,
    updateEnv,
    StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_map, bind_pure_comp,
    simulateQ_pure, simulateQ_bind, simulateQ_map, StateT.run_pure, pure_bind, map_pure,
    QueryImpl.flattenStateT, StateT.run_mk, actual, Functor.map_map, Prod.map_def, id_eq] using core

/-- The original full logged Beacon agreement program retains its mutable request environment, owners and complete concrete provider/native state through every adaptive continuation. -/
theorem source_program {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (work : OracleComp RegistrationAgreementExecutor.Spec Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env (Auxiliary := Auxiliary))
    (before : ActualState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (((simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement setup owner oneTime) work).run owners).run environment)).run before =
      (fun result => (((result.1, owners), result.2.1), result.2.2)) <$>
        (simulateQ (actual setup ambient selected pairs publicKey challenge candidate owner oneTime).flattenStateT work).run (environment, before) := by
  induction work using OracleComp.inductionOn generalizing owners environment before with
  | pure value => rfl
  | query_bind request next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [source_query]
    simp only [bind_map_left, map_bind, ih]

/-- The evaluated Word Beacon controller is the original fully logged source agreement, preserving every actual request, owners/environment, Native/platform/private state and original root occurrence. -/
theorem beacon_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env (Auxiliary := Auxiliary))
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (fun result => (((RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate candidate <$> result.1, owners), result.2.1),
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate result.2.2)) <$>
      (simulateQ (symbolic setup ambient selected pairs publicKey challenge candidate owner oneTime).flattenStateT
        (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)).run (environment, before) =
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (((simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement setup owner oneTime)
        (RegistrationAgreementExecutor.beacon authenticated)).run owners).run environment)).run
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  rw [source_program]
  have same := congrArg (Functor.map (fun result => (((result.1, owners), result.2.1), result.2.2)))
    (RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.beacon candidate (project setup.hmac candidate)
      (actual setup ambient selected pairs publicKey challenge candidate owner oneTime).flattenStateT
      (symbolic setup ambient selected pairs publicKey challenge candidate owner oneTime).flattenStateT
      (coupled setup ambient selected pairs publicKey challenge candidate owner oneTime) authenticated (environment, before))
  simpa only [Functor.map_map, RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.output, project] using same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconLogged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconLogged.coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconLogged.coupled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconLogged.source_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconLogged.source_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconLogged.source_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconLogged.source_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconLogged.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconLogged.beacon_source
