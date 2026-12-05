-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeEarly
/-! The exact ordinal-indexed archival client is the existing complete early ordinary-KEM experiment. The bridge preserves every failed/unmatched callback and actual Native/platform/private-pool/getter history while projecting only private root-trace and Book bookkeeping. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedEarly
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface (State TraceState Book OnlineState eraseTrace eraseBook embedBook)
open RegistrationNativePlatformPublicAdapterArchivalIndexedFamily (Spec exposed root)
open RegistrationNativePlatformPublicAdapterArchivalWordModeEarly (RoutedSpec online)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (selectedAccept : Nat)

noncomputable def compile : QueryImpl (Spec (n := n) (source := source))
    (OracleComp (RoutedSpec (n := n) (source := source) (E := E) (KemSK := KemSK))) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (exposed selectedAccept query))
    (root setup checks query)

noncomputable def plain (candidate : MlKemSharedSecret) : QueryImpl (Spec (n := n) (source := source))
    (StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.plain setup ambient selected pairs publicKey challenge candidate (exposed selectedAccept query))
    (root setup checks query)

/-- Each indexed template operation preserves the exact native/platform/pool/getter marginal after dropping only private root traces. -/
theorem query_erase_trace (candidate : MlKemSharedSecret) (query : (Spec (n := n) (source := source)).Domain)
    (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id eraseTrace <$>
      (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.actual setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run before =
      (plain setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run (eraseTrace before) :=
  RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.program_erase_trace setup ambient selected pairs publicKey challenge candidate
    (exposed selectedAccept query) (root setup checks query) before

/-- The complete early KEM service keeps the same exact indexed operation and operational state while erasing only its private persistent Book. -/
theorem query_erase_book (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (candidate : MlKemSharedSecret) (query : (Spec (n := n) (source := source)).Domain)
    (before : OnlineState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id eraseBook <$>
      (simulateQ (online setup ambient selected pairs publicKey challenge candidate)
        (compile setup checks selectedAccept query)).run before =
      (plain setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run (eraseBook before) :=
  RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.program_erase_book setup correct ambient selected pairs publicKey challenge candidate
    (exposed selectedAccept query) (root setup checks query) before

/-- The full adaptive indexed archival run is the existing early KEM experiment with the same complete operational execution for every incoming private Book. -/
theorem program_source (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (candidate : MlKemSharedSecret)
    (work : OracleComp (Spec (n := n) (source := source)) Value)
    (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) (book : Book) :
    Prod.map id eraseTrace <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.actual setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run before =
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


/-- The complete indexed first/capture/normalized-reveal/post observation starts from the same cold Native sample in the existing early KEM experiment; failed or absent selected calls remain included. -/
theorem archive_cold_source (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (candidate : MlKemSharedSecret)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (native : Native (n := n) (source := source) (P := P)) (book : Book)
    (past : RegistrationNativePlatformPublicAdapterArchivalCapture.Archive)
    (first : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (after : RustM Value → RegistrationNativePlatformPublicAdapterArchivalCapture.Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.actual setup checks ambient selected pairs publicKey challenge selectedAccept candidate)
      (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program created native.1 past first after)).run
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate
          (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native)) =
      Prod.fst <$> (simulateQ (online setup ambient selected pairs publicKey challenge candidate)
        (simulateQ (compile setup checks selectedAccept)
          (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program created native.1 past first after))).run
            (((native, book), PqxdhLiveKemBirth.empty), none) := by
  have same := congrArg (Functor.map Prod.fst)
    (program_source setup checks ambient selected pairs publicKey challenge selectedAccept correct candidate
      (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program created native.1 past first after)
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate
        (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native)) book)
  simpa only [Functor.map_map, Prod.map_def, id_eq,
    RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold_source] using same

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.query_erase_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.query_erase_trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.query_erase_book' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.query_erase_book

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.archive_cold_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.archive_cold_source

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedEarly
