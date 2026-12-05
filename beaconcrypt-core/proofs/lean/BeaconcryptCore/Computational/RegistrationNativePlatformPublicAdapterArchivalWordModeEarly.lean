-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeTyped
import BeaconcryptCore.Computational.RegistrationNativeKemRouting
/-! Complete selected/ordinary callback modes are the existing early ordinary-KEM experiment with genuine ordinary encapsulation on the public ambient route. Only private root trace/Book coordinates are erased; full native/platform/pool/getter histories remain literal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeEarly
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface (Spec State TraceState Book OnlineState eraseTrace eraseBook embedBook)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

noncomputable def plain (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (exposed : Bool) :
    QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp)
  | .inl (.inr (.inr key)) => if exposed then
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual setup ambient selected pairs publicKey challenge candidate (.inl (.inr (.inr key)))
    else StateT.lift (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key))
  | query => RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual setup ambient selected pairs publicKey challenge candidate query

/-- Erasing only the private root trace keeps exact selected/ordinary primitive replies and the full operational native/platform/pool/getter state. -/
theorem query_erase_trace (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (exposed : Bool)
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id eraseTrace <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed query).run before =
      (plain setup ambient selected pairs publicKey challenge candidate exposed query).run (eraseTrace before) := by
  rcases query with (ambientQuery | (poolQuery | key)) | (rootRequest | publicQuery)
  · exact RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.query_erase_trace setup ambient selected pairs publicKey challenge candidate _ before
  · exact RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.query_erase_trace setup ambient selected pairs publicKey challenge candidate _ before
  · cases exposed with
    | true => exact RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.query_erase_trace setup ambient selected pairs publicKey challenge candidate _ before
    | false =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
        RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.actual, plain,
        Bool.false_eq_true, ite_false, StateT.run_lift, eraseTrace, bind_pure_comp, Functor.map_map]
      rfl
  · exact RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.query_erase_trace setup ambient selected pairs publicKey challenge candidate _ before
  · exact RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.query_erase_trace setup ambient selected pairs publicKey challenge candidate _ before


abbrev RootAmbient := RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.Ambient (n := n) (source := source) (E := E)
abbrev RoutedSpec := RegistrationNativeKemInterface.Spec
  (RootAmbient (n := n) (source := source) (E := E) + RegistrationNativeKemInterface.EncapsulationSpec) KemSK

def compile (exposed : Bool) : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))
    (OracleComp (RoutedSpec (n := n) (source := source) (E := E) (KemSK := KemSK))) :=
  RegistrationNativeKemRouting.route exposed ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile

noncomputable def online (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) :
    QueryImpl (RoutedSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
      (StateT (OnlineState (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp) :=
  RegistrationNativeKemEarlyOnline.online setup.baseImpl setup.kem
    (RegistrationNativeKemRouting.publicAmbient setup.baseImpl setup.kem
      (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.other setup ambient (PqxdhJointDhExtractFamily.actualExtract setup.hmac)))
    selected pairs publicKey challenge candidate


/-- Selected callbacks use the existing early getter; ordinary callbacks use genuine public encapsulation, with the same complete operational marginal for arbitrary incoming Book. -/
theorem query_erase_book (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (exposed : Bool)
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : OnlineState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id eraseBook <$>
      (simulateQ (online setup ambient selected pairs publicKey challenge candidate) (compile exposed query)).run before =
      (plain setup ambient selected pairs publicKey challenge candidate exposed query).run (eraseBook before) := by
  have old := RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.query_erase_book setup correct ambient
    selected pairs publicKey challenge candidate query before
  rcases query with (ambientQuery | (poolQuery | key)) | (rootRequest | publicQuery)
  all_goals simp only [compile, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile,
    simulateQ_spec_query, RegistrationNativeKemRouting.route, plain, online,
    RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.online] at old ⊢
  · exact old
  · cases poolQuery <;> exact old
  · cases exposed with
    | true =>
      simp only [ite_true, simulateQ_spec_query]
      rcases before with ⟨⟨auxiliary, pool⟩, phase⟩
      cases phase <;> exact old
    | false =>
      simp only [Bool.false_eq_true, ite_false, simulateQ_spec_query,
        RegistrationNativeKemEarlyOnline.online, RegistrationNativeKemEarlyOnline.carry,
        RegistrationNativeKemCandidateReserved.reserved, RegistrationNativeKemReservation.reserved,
        RegistrationNativeKemInterface.source, RegistrationNativeKemRouting.publicAmbient,
        StateT.run, StateT.lift, bind_pure_comp, eraseBook, Functor.map_map]
      rfl
  · exact old
  · exact old

/-- Arbitrary adaptive exact source programs retain their whole native/platform/pool/getter marginal when erasing only private root instrumentation. -/
theorem program_erase_trace (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (exposed : Bool) (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id eraseTrace <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed) work).run before =
      (simulateQ (plain setup ambient selected pairs publicKey challenge candidate exposed) work).run (eraseTrace before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ eraseTrace
    (query_erase_trace setup ambient selected pairs publicKey challenge candidate exposed) work before


/-- Every adaptive actual root/Book client has the same full Native/platform/pool/getter execution under the existing complete early ordinary-KEM experiment. -/
theorem program_erase_book (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (exposed : Bool) (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : OnlineState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id eraseBook <$>
      (simulateQ (online setup ambient selected pairs publicKey challenge candidate)
        (simulateQ (compile exposed) work)).run before =
      (simulateQ (plain setup ambient selected pairs publicKey challenge candidate exposed) work).run (eraseBook before) := by
  simpa only [QueryImpl.simulateQ_compose] using
    OracleComp.map_run_simulateQ_eq_of_query_map_eq
      (online setup ambient selected pairs publicKey challenge candidate ∘ₛ compile exposed)
      (plain setup ambient selected pairs publicKey challenge candidate exposed)
      eraseBook (query_erase_book setup correct ambient selected pairs publicKey challenge candidate exposed) work before


/-- Original root tracing and the actual complete early KEM experiment preserve the same joint native/platform/pool/getter result for every incoming private Book. -/
theorem program_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (exposed : Bool) (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) (book : Book) :
    Prod.map id eraseTrace <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed) work).run before =
      Prod.map id eraseBook <$>
        (simulateQ (online setup ambient selected pairs publicKey challenge candidate)
          (simulateQ (compile exposed) work)).run (embedBook book before) := by
  rw [program_erase_trace, program_erase_book setup correct]
  rfl


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.query_erase_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.query_erase_trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.query_erase_book' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.query_erase_book

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.program_erase_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.program_erase_trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.program_erase_book' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.program_erase_book

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.program_source

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeEarly
