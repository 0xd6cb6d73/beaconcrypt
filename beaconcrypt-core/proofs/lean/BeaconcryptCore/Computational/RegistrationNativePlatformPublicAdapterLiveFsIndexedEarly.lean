-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeEarly
/-! The live indexed template uses the existing early KEM service while retaining each callback observation and the original operational state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface (State TraceState Book OnlineState eraseTrace eraseBook embedBook)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec exposed liveRoot)
open RegistrationNativePlatformPublicAdapterArchivalWordModeEarly (RoutedSpec online)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (selectedAccept : Nat)

noncomputable def compile : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK))
    (OracleComp (RoutedSpec (n := n) (source := source) (E := E) (KemSK := KemSK))) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (exposed selectedAccept query))
    (liveRoot setup checks query)

noncomputable def plain (candidate : MlKemSharedSecret) : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK))
    (StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.plain setup ambient selected pairs publicKey challenge candidate (exposed selectedAccept query))
    (liveRoot setup checks query)

noncomputable def actual (candidate : MlKemSharedSecret) : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK))
    (StateT (TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate (exposed selectedAccept query))
    (liveRoot setup checks query)

/-- Each indexed template operation preserves the exact native/platform/pool/getter marginal after dropping only private root traces. -/
theorem query_erase_trace (candidate : MlKemSharedSecret) (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id eraseTrace <$>
      (actual setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run before =
      (plain setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run (eraseTrace before) :=
  RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.program_erase_trace setup ambient selected pairs publicKey challenge candidate
    (exposed selectedAccept query) (liveRoot setup checks query) before

/-- The complete early KEM service keeps the same exact indexed operation and operational state while erasing only its private persistent Book. -/
theorem query_erase_book (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (candidate : MlKemSharedSecret) (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (before : OnlineState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id eraseBook <$>
      (simulateQ (online setup ambient selected pairs publicKey challenge candidate)
        (compile setup checks selectedAccept query)).run before =
      (plain setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run (eraseBook before) :=
  RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.program_erase_book setup correct ambient selected pairs publicKey challenge candidate
    (exposed selectedAccept query) (liveRoot setup checks query) before

/-- The full adaptive indexed archival run is the existing early KEM experiment with the same complete operational execution for every incoming private Book. -/
theorem program_source (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (candidate : MlKemSharedSecret)
    (work : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Value)
    (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) (book : Book) :
    Prod.map id eraseTrace <$>
      (simulateQ (actual setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run before =
      Prod.map id eraseBook <$>
        (simulateQ (online setup ambient selected pairs publicKey challenge candidate)
          (simulateQ (compile setup checks selectedAccept) work)).run (embedBook book before) := by
  have traced := OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ eraseTrace
    (query_erase_trace setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work before
  have booked := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (online setup ambient selected pairs publicKey challenge candidate ∘ₛ compile setup checks selectedAccept)
    (plain setup checks ambient selected pairs publicKey challenge selectedAccept candidate) eraseBook
    (query_erase_book setup checks ambient selected pairs publicKey challenge selectedAccept correct candidate) work (embedBook book before)
  simpa only [QueryImpl.simulateQ_compose, embedBook, eraseBook, eraseTrace] using traced.trans booked.symm



end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.plain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.plain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.actual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.query_erase_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.query_erase_trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.query_erase_book' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.query_erase_book

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.program_source
