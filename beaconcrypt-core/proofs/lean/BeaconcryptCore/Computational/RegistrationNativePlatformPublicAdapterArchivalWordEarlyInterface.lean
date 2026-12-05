-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordArchiveFamily
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemInterface
import BeaconcryptCore.Computational.RegistrationNativeKemEarlySource
import BeaconcryptCore.Computational.RegistrationNativeKemEarlyObservedSource
/-! The exact current root/Book client is reassociated with the existing complete early ordinary-KEM experiment. Only private trace/Book coordinates are projected in the observational bridge; actual Native/platform/pool/getter state and every typed result remain literal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
private theorem pure_apply {T A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : T) : (pure value : StateT T m A) before = pure (value, before) := rfl

variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev State := RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.ActualState
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
abbrev TraceState := RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualState
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
abbrev Book := RegistrationNativePlatformPublicAdapterArchivalRootService.State
abbrev OnlineState := RegistrationNativeKemEarlyOnline.State (Native (n := n) (source := source) (P := P) × Book) KemSK

def eraseTrace (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    State (n := n) (source := source) (P := P) (KemSK := KemSK) := (before.1, before.2.1)

def eraseBook (before : OnlineState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    State (n := n) (source := source) (P := P) (KemSK := KemSK) := (before.1.1.1, (before.1.2, before.2))

/-- Forgetting the private root trace keeps each full actual native/platform/pool/getter result; the running source never reads that trace. -/
theorem query_erase_trace (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id eraseTrace <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate query).run before =
      (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual setup ambient selected pairs publicKey challenge candidate query).run (eraseTrace before) := by
  rcases query with (ambientQuery | kemQuery) | (rootRequest | publicQuery)
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.configuration,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.liftAmbient,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual,
    eraseTrace, StateT.run, Functor.map_map]
  all_goals first | rfl | exact id_map _

/-- Arbitrary adaptive exact source programs retain their whole native/platform/pool/getter marginal when erasing only private root instrumentation. -/
theorem program_erase_trace (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id eraseTrace <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual setup ambient selected pairs publicKey challenge candidate) work).run (eraseTrace before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ eraseTrace
    (query_erase_trace setup ambient selected pairs publicKey challenge candidate) work before

noncomputable def online (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK))
      (StateT (OnlineState (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp) :=
  RegistrationNativeKemEarlyOnline.online setup.baseImpl setup.kem
    (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.other setup ambient (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
    selected pairs publicKey challenge candidate

/-- Each original root/Book callback under the complete early ordinary-KEM service retains its exact full Native/platform/pool/getter marginal; only private Book bookkeeping is erased. -/
theorem query_erase_book (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : OnlineState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id eraseBook <$>
      (simulateQ (online setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile query)).run before =
      (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual setup ambient selected pairs publicKey challenge candidate query).run (eraseBook before) := by
  rcases before with ⟨⟨⟨native, book⟩, pool⟩, phase⟩
  rcases query with (ambientQuery | (poolQuery | key)) | (rootRequest | publicQuery)
  · simp only [online, RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile, simulateQ_spec_query,
      RegistrationNativeKemEarlyOnline.online, RegistrationNativeKemEarlyOnline.carry,
      RegistrationNativeKemCandidateReserved.reserved, RegistrationNativeKemReservation.reserved,
      RegistrationNativeKemInterface.source, RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.other,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.liftAmbient,
      eraseBook, StateT.run, Functor.map_map]
    rfl
  · cases poolQuery <;> simp only [online, RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile, simulateQ_spec_query,
      RegistrationNativeKemEarlyOnline.online, RegistrationNativeKemEarlyOnline.carry,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual,
      RegistrationNativeSecretWordKemEarly.actual, RegistrationNativeSecretWordKemEarly.actualOrdinary,
      RegistrationNativeKemCandidateReserved.reserved, RegistrationNativeKemReservation.reserved,
      RegistrationNativeKemInterface.source, eraseBook, StateT.run, Functor.map_map]
    case create =>
      cases found : pairs[pool.keys.length]? <;> simp only [map_pure, Functor.map_map]
      all_goals rfl
    case decapsulate handle ciphertext =>
      cases found : pool.keys[handle]? <;> simp only [bind_pure_comp, Functor.map_map]
      · rfl
      · split <;> simp only [map_pure, Functor.map_map] <;> rfl
    case reveal handle => rfl
  · cases phase with
    | none =>
      by_cases matching : key = publicKey <;>
        simp only [online, RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile, simulateQ_spec_query,
          RegistrationNativeKemEarlyOnline.online, RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual,
          RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual, RegistrationNativeSecretWordKemEarly.actual,
          eraseBook, StateT.run, matching, ite_true, ite_false, map_bind, map_pure]
      all_goals rfl
    | some marker =>
      simp only [online, RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile, simulateQ_spec_query,
        RegistrationNativeKemEarlyOnline.online, RegistrationNativeKemEarlyOnline.carry,
        RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual,
        RegistrationNativeSecretWordKemEarly.actual, RegistrationNativeSecretWordKemEarly.actualOrdinary,
        RegistrationNativeKemCandidateReserved.reserved, RegistrationNativeKemReservation.reserved,
        RegistrationNativeKemInterface.source, eraseBook, StateT.run, StateT.lift, bind_pure_comp, Functor.map_map]
      rfl
  · have same := congrArg (Functor.map (fun reply => (reply, (native, (pool, phase)))))
      (RegistrationNativePlatformPublicAdapterArchivalRootService.real_reply setup.source setup.hmac correct rootRequest book)
    simpa only [online, RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile, simulateQ_spec_query,
      RegistrationNativeKemEarlyOnline.online, RegistrationNativeKemEarlyOnline.carry,
      RegistrationNativeKemCandidateReserved.reserved, RegistrationNativeKemReservation.reserved,
      RegistrationNativeKemInterface.source, RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.other,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual,
      eraseBook, StateT.run, pure_apply, Functor.map_map, Prod.map_def, id_eq, map_pure] using same
  · have same := congrArg (Functor.map (fun reply => (reply, (native, (pool, phase)))))
      (RegistrationNativePlatformPublicAdapterArchivalRootService.public_real setup.hmac publicQuery.1 publicQuery.2 book)
    simpa only [online, RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile, simulateQ_spec_query,
      RegistrationNativeKemEarlyOnline.online, RegistrationNativeKemEarlyOnline.carry,
      RegistrationNativeKemCandidateReserved.reserved, RegistrationNativeKemReservation.reserved,
      RegistrationNativeKemInterface.source, RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.other,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual,
      eraseBook, StateT.run, pure_apply, Functor.map_map, Prod.map_def, id_eq, map_pure] using same

/-- Every adaptive actual root/Book client has the same full Native/platform/pool/getter execution under the existing complete early ordinary-KEM experiment. -/
theorem program_erase_book (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : OnlineState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id eraseBook <$>
      (simulateQ (online setup ambient selected pairs publicKey challenge candidate)
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile work)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual setup ambient selected pairs publicKey challenge candidate) work).run (eraseBook before) := by
  simpa only [QueryImpl.simulateQ_compose] using
    OracleComp.map_run_simulateQ_eq_of_query_map_eq
      (online setup ambient selected pairs publicKey challenge candidate ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile)
      (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual setup ambient selected pairs publicKey challenge candidate)
      eraseBook (query_erase_book setup correct ambient selected pairs publicKey challenge candidate) work before

def embedBook (book : Book) (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    OnlineState (n := n) (source := source) (P := P) (KemSK := KemSK) := (((before.1, book), before.2.1.1), before.2.1.2)

/-- Original root tracing and the actual complete early KEM experiment preserve the same joint native/platform/pool/getter result for every incoming private Book. -/
theorem program_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) (book : Book) :
    Prod.map id eraseTrace <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate) work).run before =
      Prod.map id eraseBook <$>
        (simulateQ (online setup ambient selected pairs publicKey challenge candidate)
          (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile work)).run (embedBook book before) := by
  rw [program_erase_trace, program_erase_book setup correct]
  rfl

def cold (native : Native (n := n) (source := source) (P := P)) :
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := source) (P := P) (KemSK := KemSK) :=
  (native, ((RegistrationNativeSecretWordKemPool.empty, none), []))

/-- Cold actual Word initialization restores the same complete native/platform sample with empty private pool/getter/root trace, independently of the hidden candidate. -/
theorem cold_source (hmac : PqxdhSecretInputKdf.HmacSha512) (candidate : MlKemSharedSecret)
    (native : Native (n := n) (source := source) (P := P)) (book : Book) :
    embedBook book (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project hmac candidate (cold (KemSK := KemSK) native)) =
      (((native, book), PqxdhLiveKemBirth.empty), none) := rfl

/-- The exact complete archival first/capture/normalized reveal/post observation from the same cold native sample has the existing early KEM source semantics for arbitrary prior Book/cache. -/
theorem archive_cold_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (native : Native (n := n) (source := source) (P := P)) (book : Book)
    (past : RegistrationNativePlatformPublicAdapterArchivalCapture.Archive)
    (first : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (after : RustM Value → RegistrationNativePlatformPublicAdapterArchivalCapture.Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootClient.client setup checks created native.1 past first after)).run
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate (cold native)) =
      Prod.fst <$> (simulateQ (online setup ambient selected pairs publicKey challenge candidate)
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile
          (RegistrationNativePlatformPublicAdapterArchivalRootClient.client setup checks created native.1 past first after))).run
            (((native, book), PqxdhLiveKemBirth.empty), none) := by
  have same := congrArg (Functor.map Prod.fst)
    (program_source setup correct ambient selected pairs publicKey challenge candidate
      (RegistrationNativePlatformPublicAdapterArchivalRootClient.client setup checks created native.1 past first after)
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate (cold native)) book)
  simpa only [Functor.map_map, Prod.map_def, id_eq, cold_source] using same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.query_erase_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.query_erase_trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.program_erase_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.program_erase_trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.query_erase_book' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.query_erase_book

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.program_erase_book' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.program_erase_book

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.archive_cold_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.archive_cold_source
