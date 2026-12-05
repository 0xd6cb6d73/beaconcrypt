-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedOrigin
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector
/-! Selected and ordinary source callbacks preserve the actual timed root collector, including the original request, reply and pre-call native/provider state. The private mode only routes the selected getter; it does not synthesize occurrence ancestry from equal output roots. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCollector
open PqxdhKemIndCca PqxdhSecretInputKdf
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector (Base Book Trace Spec project)
variable {I KemSK E P Value : Type} {base : OracleSpec I} {n : Nat} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (correct : SourceRootCorrect setup.source setup.hmac)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
variable (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)

include correct in
/-- Every selected or ordinary source leaf has the same original timed collector occurrence and complete native/provider reply under projection. -/
theorem query
    (request : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : (Base (n := n) (source := source) (P := P) (KemSK := KemSK) × Book) ×
      Trace (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (project setup.hmac) <$>
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
          (RegistrationNativePlatformPublicAdapterArchivalWordModeBook.ordinary setup ambient selected pairs publicKey challenge candidate exposed)
          setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac)) request).run before =
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed request).run
        (project setup.hmac before) := by
  rcases request with (ambientQuery | (poolQuery | key)) | (rootRequest | publicQuery)
  · exact RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.query setup correct ambient selected pairs publicKey challenge candidate _ before
  · exact RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.query setup correct ambient selected pairs publicKey challenge candidate _ before
  · cases exposed with
    | true => exact RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.query setup correct ambient selected pairs publicKey challenge candidate _ before
    | false =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.record,
        RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation,
        RegistrationNativePlatformPublicAdapterArchivalWordModeBook.ordinary,
        RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.plain,
        RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
        RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.actual,
        Bool.false_eq_true, ite_false, project, StateT.lift, StateT.run, bind_pure_comp, Functor.map_map]
      rfl
  · exact RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.query setup correct ambient selected pairs publicKey challenge candidate _ before
  · exact RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.query setup correct ambient selected pairs publicKey challenge candidate _ before

include correct in
/-- Entire adaptive selected or ordinary callbacks retain the original timed root occurrences and full operational state jointly. -/
theorem program
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : (Base (n := n) (source := source) (P := P) (KemSK := KemSK) × Book) ×
      Trace (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (project setup.hmac) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
          (RegistrationNativePlatformPublicAdapterArchivalWordModeBook.ordinary setup ambient selected pairs publicKey challenge candidate exposed)
          setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac))) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed) work).run
        (project setup.hmac before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (project setup.hmac)
    (query setup correct ambient selected pairs publicKey challenge candidate exposed) work before

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCollector.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCollector.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCollector.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCollector.program

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCollector
