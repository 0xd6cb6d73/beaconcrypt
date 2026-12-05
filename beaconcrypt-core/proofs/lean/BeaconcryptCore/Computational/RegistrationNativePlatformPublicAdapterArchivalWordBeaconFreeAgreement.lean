-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive
/-! The actual logged Beacon Word agreement is reified as a candidate-free free program. Native coins, owner-specific classical inputs, every logged request and the private KEM/root callback remain executable and retain their full joint real interpretation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativeBeaconFrontend (Owner)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (Spec WordState)
variable {n : Nat} {I KemSK E P Auxiliary Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Env := RegistrationWorldAgreementCompiler.EnvState Auxiliary
abbrev M (Value : Type) := StateT (Env (Auxiliary := Auxiliary)) (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))) Value

noncomputable def agreement (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec
      (M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)) := fun request => do
  modify fun env => {env with requests := env.requests ++ RegistrationWorldAgreement.recorded request.1}
  StateT.lift (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive setup owner oneTime)
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) request))

/-- Each candidate-free logged agreement callback has exactly the complete concrete real provider interpretation, including the actual mutable request journal. -/
theorem query_interpreted (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) (environment : Env (Auxiliary := Auxiliary)) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
      ((agreement setup owner oneTime query).run environment) =
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconLogged.symbolic setup ambient selected pairs publicKey challenge candidate
        owner oneTime query).run environment := by
  funext before
  simp only [agreement, StateT.run_bind, StateT.run_modify, pure_bind,
    StateT.run_lift, bind_pure_comp, simulateQ_map,
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.program_interpreted,
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconLogged.symbolic]

/-- Every adaptive candidate-free logged agreement continuation retains the exact complete real operational execution. -/
theorem program_interpreted (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec Value) (environment : Env (Auxiliary := Auxiliary)) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
      ((simulateQ (agreement setup owner oneTime) work).run environment) =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconLogged.symbolic setup ambient selected pairs publicKey challenge candidate
        owner oneTime) work).run environment :=
  simulateQ_StateT_compose (agreement setup owner oneTime)
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconLogged.symbolic setup ambient selected pairs publicKey challenge candidate owner oneTime)
    (query_interpreted setup ambient selected pairs publicKey challenge candidate owner oneTime) work environment

noncomputable def afterAuthentication (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse) :
    RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM (n := n) (source := source) (E := E) (KemSK := KemSK)
      (Auxiliary := Auxiliary) (RustM (Option Pqxdh.Bytes)) := fun owners environment => do
  let agreed ← (simulateQ (agreement setup owner oneTime)
    (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)).run environment
  ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word setup wire index owner agreed.1).run owners).run agreed.2

/-- The complete candidate-free post-authentication AST exactly realizes the earlier concrete Word callback, without using the candidate in its program. -/
theorem afterAuthentication_interpreted (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env (Auxiliary := Auxiliary))
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
      (((afterAuthentication setup wire index owner oneTime authenticated).run owners).run environment)).run before =
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconAfterAuthentication.word setup ambient selected pairs publicKey challenge candidate
        wire index owner oneTime authenticated owners environment before := by
  change (simulateQ
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
    (do
      let agreed ← (simulateQ (agreement setup owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)).run environment
      ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word setup wire index owner agreed.1).run owners).run agreed.2)).run before = _
  simp only [simulateQ_bind, StateT.run_bind, program_interpreted,
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconAfterAuthentication.word,
    simulateQ_flattenStateT_run, bind_assoc, pure_bind]

/-- The full actual logged agreement and first-record/open/install/abort source callback is the real interpretation of the candidate-free AST, preserving complete source and private state. -/
theorem afterAuthentication_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env (Auxiliary := Auxiliary))
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (((afterAuthentication setup wire index owner oneTime authenticated).run owners).run environment)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.afterAuthentication setup wire index owner oneTime authenticated).run owners).run environment)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  rw [afterAuthentication_interpreted]
  exact RegistrationNativePlatformPublicAdapterArchivalWordBeaconAfterAuthentication.word_source setup ambient selected pairs publicKey challenge candidate
    wire index owner oneTime authenticated owners environment before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.query_interpreted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.query_interpreted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.program_interpreted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.program_interpreted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication_interpreted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication_interpreted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication_source
