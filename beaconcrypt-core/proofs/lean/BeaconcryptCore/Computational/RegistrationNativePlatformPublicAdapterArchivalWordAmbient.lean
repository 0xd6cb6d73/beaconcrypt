-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFinish
/-! The same actual native/Current service preserves every literal query, reply and full Native/platform state while the private Word/provider/root trace projects. These local laws also cover the original source get/put wrapper and add no inspection call. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAmbient
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev ActualSpec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev WordSpec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

def sourceAmbient : QueryImpl (Ambient (n := n) (source := source) (E := E))
    (OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK))) :=
  fun query => (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inl query))

def wordAmbient : QueryImpl (Ambient (n := n) (source := source) (E := E))
    (OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK))) :=
  fun query => (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl query)

/-- The literal native/Current query retains its actual reply and complete Native/platform/private state under Word projection. -/
theorem query (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (request : (Ambient (n := n) (source := source) (E := E)).Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (wordAmbient request)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (sourceAmbient request)).run (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  simp only [sourceAmbient, wordAmbient, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project, StateT.run, Functor.map_map, Prod.map_def, id_eq]

/-- Arbitrary adaptive actual native/Current continuations retain their entire reply, operational poststate and private original root history. -/
theorem program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (work : OracleComp (Ambient (n := n) (source := source) (E := E)) Value)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (simulateQ wordAmbient work)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (simulateQ sourceAmbient work)).run (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  simpa only [QueryImpl.simulateQ_compose] using
    OracleComp.map_run_simulateQ_eq_of_query_map_eq
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate ∘ₛ wordAmbient)
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate ∘ₛ sourceAmbient)
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate)
      (query setup ambient selected pairs publicKey challenge candidate) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAmbient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAmbient.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAmbient.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAmbient.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAmbient.program
