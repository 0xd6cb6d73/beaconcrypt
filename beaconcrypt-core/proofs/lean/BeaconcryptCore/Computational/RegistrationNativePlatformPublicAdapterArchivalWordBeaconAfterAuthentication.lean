-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation
/-! The same actual logged Beacon agreement and corrected first-record/install continuation run jointly in the Word/provider interpretation. All source failures and complete mutable state remain in the comparison. This is the real interpretation, separate from its later primitive-family bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconAfterAuthentication
open PqxdhKemIndCca
open RegistrationNativeBeaconFrontend (Owner)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK E P Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev WordState := RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
abbrev ActualState := RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualState
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
abbrev Env := RegistrationWorldAgreementCompiler.EnvState Auxiliary
abbrev Owners := RegistrationNativeBeaconFrontend.State source

noncomputable def word (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (owners : Owners (source := source)) (environment : Env (Auxiliary := Auxiliary))
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ProbComp (((RustM (Option Pqxdh.Bytes) × Owners (source := source)) × Env (Auxiliary := Auxiliary)) × WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) := do
  let agreed ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconLogged.symbolic setup ambient
    selected pairs publicKey challenge candidate owner oneTime).flattenStateT
    (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)).run (environment, before)
  (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word setup wire index owner agreed.1).run owners).run agreed.2.1)).run agreed.2.2

private noncomputable def continuation (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source)
    (agreed : ((RustM agreement.AgreementEffect × Owners (source := source)) × Env (Auxiliary := Auxiliary)) × ActualState (n := n) (source := source) (P := P) (KemSK := KemSK)) :=
  (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
    (((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement setup wire index owner agreed.1.1.1)).run agreed.1.1.2).run agreed.1.2)).run agreed.2

/-- The actual post-authentication Beacon callback retains its complete logged agreement, first-record/open/install/abort result and all owners/environment/native/provider/root-trace state in the same Word execution. -/
theorem word_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (owners : Owners (source := source)) (environment : Env (Auxiliary := Auxiliary))
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      word setup ambient selected pairs publicKey challenge candidate wire index owner oneTime authenticated owners environment before =
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.afterAuthentication setup wire index owner oneTime authenticated).run owners).run environment)).run
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  have same := congrArg (fun work => work >>= fun value => continuation setup ambient selected pairs publicKey challenge candidate wire index owner value)
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconLogged.beacon_source setup ambient selected pairs publicKey challenge candidate
      owner oneTime authenticated owners environment before)
  simpa only [word, map_bind, RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word_source,
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.source_factor,
    simulateQ_bind, StateT.run_bind, bind_map_left, continuation] using same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconAfterAuthentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconAfterAuthentication.word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconAfterAuthentication.word_source
