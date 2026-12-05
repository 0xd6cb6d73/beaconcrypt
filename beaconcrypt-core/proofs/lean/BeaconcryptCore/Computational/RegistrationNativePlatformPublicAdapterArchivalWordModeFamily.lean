-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily
/-! Selected and ordinary callback modes share one persistent correlated Extract family and the exact private original-root trace. Ordinary encapsulation is sampled from the genuine implementation as a literal Word; the candidate remains exclusively inside the family challenger. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeFamily
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient (LocalSpec Spec)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily (instrument update)
open RegistrationNativeSecretWord (Word)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

noncomputable def ordinary (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) :
    QueryImpl (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
      (StateT (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp)
  | .inr (.inr (.inr key)) => if exposed then
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary setup ambient selected pairs publicKey challenge (.inr (.inr (.inr key)))
    else StateT.lift (Prod.map id Word.literal <$>
      simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key))
  | query => RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary setup ambient selected pairs publicKey challenge query

noncomputable def family (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) :=
  instrument (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.implementation setup.hmac
    (ordinary setup ambient selected pairs publicKey challenge exposed))

noncomputable def real (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) :=
  instrument (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.real setup.source setup.hmac
    (ordinary setup ambient selected pairs publicKey challenge exposed) candidate)

noncomputable def sourceReal (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) :=
  instrument (RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.sourceReal setup.source setup.hmac
    (ordinary setup ambient selected pairs publicKey challenge exposed) candidate)

/-- Private original-root instrumentation commutes with the real correlated family interpretation and adds no challenger query. -/
theorem query_real (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (exposed : Bool) (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
      ((family setup ambient selected pairs publicKey challenge exposed query).run before) =
      (real setup ambient selected pairs publicKey challenge candidate exposed query).run before := by
  change simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
    ((fun result => (result.1, update query before result.1 result.2)) <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.implementation setup.hmac
        (ordinary setup ambient selected pairs publicKey challenge exposed) query).run before) =
    (fun result => (result.1, update query before result.1 result.2)) <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.real setup.source setup.hmac
        (ordinary setup ambient selected pairs publicKey challenge exposed) candidate query).run before
  rw [simulateQ_map, RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.query_real setup.source setup.hmac correct]


/-- The concrete ordinary native/Current and Early services plus private root instrumentation are exactly the actual real Word root-trace provider. -/
theorem source_eq (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (exposed : Bool) :
    sourceReal setup ambient selected pairs publicKey challenge candidate exposed =
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed := by
  funext query before
  rcases before with ⟨native, early, past⟩
  rcases query with ambientQuery | (((otherQuery | (poolQuery | key)) | rootRequest) | publicQuery)
  all_goals cases exposed
  all_goals simp only [sourceReal, instrument, update,
    RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
    RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.sourceReal, ordinary,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other,
    StateT.run, Functor.map_map, Bool.false_eq_true, ite_false, ite_true]
  all_goals first | rfl | exact id_map _


private theorem admitted_query_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (exposed : Bool) (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (valid : RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.Admitted query) :
    real setup ambient selected pairs publicKey challenge candidate exposed query = sourceReal setup ambient selected pairs publicKey challenge candidate exposed query := by
  funext before
  rcases query with ambientQuery | ((kernelQuery | rootRequest) | publicQuery)
  · rfl
  · rfl
  · have admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted rootRequest.1 := valid
    simp only [real, sourceReal, instrument, RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.real,
      RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.sourceReal, admitted, ite_true]
  · rfl

/-- The real family interpretation preserves the entire adaptive instrumented Word program, including its exact original-root trace. -/
theorem program_real (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (exposed : Bool) (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
      ((simulateQ (family setup ambient selected pairs publicKey challenge exposed) work).run before) =
      (simulateQ (real setup ambient selected pairs publicKey challenge candidate exposed) work).run before :=
  simulateQ_StateT_compose (family setup ambient selected pairs publicKey challenge exposed)
    (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate) (real setup ambient selected pairs publicKey challenge candidate exposed)
    (query_real setup correct ambient selected pairs publicKey challenge candidate exposed) work before

/-- Admitted Word programs retain the literal actual root service and full private trace under real family interpretation; source admission removes fallback internally. -/
theorem admitted_program_real (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (exposed : Bool) (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (valid : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.Admitted (KemSK := KemSK)))
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
      ((simulateQ (family setup ambient selected pairs publicKey challenge exposed) work).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed) work).run before := by
  rw [program_real setup correct]
  have same : simulateQ (real setup ambient selected pairs publicKey challenge candidate exposed) work =
      simulateQ (sourceReal setup ambient selected pairs publicKey challenge candidate exposed) work := by
    induction work using OracleComp.inductionOn with
    | pure value => rfl
    | query_bind query next ih =>
      have conditions := (allQueriesSatisfy_query_bind_iff _ _ _).mp valid
      simp only [simulateQ_bind, simulateQ_spec_query,
        admitted_query_source setup ambient selected pairs publicKey challenge candidate exposed query conditions.1,
        fun reply => ih reply (conditions.2 reply)]
  rw [same, source_eq]


/-- The complete actual adaptive low source run is the real interpretation of one concrete family client with the same native/platform/Early service and original root trace; its source-root admission is derived internally. -/
theorem low_program_real (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
        ((simulateQ (family setup ambient selected pairs publicKey challenge exposed)
          (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free (n := n) (source := source) (E := E) setup checks) work)).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed)
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks) work)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  rw [admitted_program_real setup correct ambient selected pairs publicKey challenge candidate exposed _
    (RegistrationNativePlatformPublicAdapterArchivalWordAdmission.low_program_admitted setup checks work)]
  exact RegistrationNativePlatformPublicAdapterArchivalWordModeTyped.low_program_source setup ambient selected pairs publicKey challenge candidate exposed checks work before


/-- Private original-root instrumentation is deterministic and preserves the exact zero/one family-query bill of each source callback. -/
theorem query_family (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ((family setup ambient selected pairs publicKey challenge exposed query).run before).IsQueryBoundP PqxdhCorrelatedExtractQueryBounds.IsFamily
      (if RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery query then 1 else 0) := by
  apply (isQueryBoundP_map_iff _ _ _).2
  exact RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.query_family setup.hmac
    (ordinary setup ambient selected pairs publicKey challenge exposed) query before

/-- Every adaptive actual Word program retains its root-query cap in the explicit correlated Extract family reduction. -/
theorem program_family (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) (cap : Nat)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (bounded : work.IsQueryBoundP (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery (n := n) (source := source) (E := E) (KemSK := KemSK)) cap) :
    ((simulateQ (family setup ambient selected pairs publicKey challenge exposed) work).run before).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsFamily cap :=
  bounded.simulateQ_run_of_step
    (fun query counted state => by simpa only [counted, ite_true] using query_family setup ambient selected pairs publicKey challenge exposed query state)
    (fun query uncounted state => by simpa only [uncounted, ite_false] using query_family setup ambient selected pairs publicKey challenge exposed query state) before


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.query_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.query_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.source_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.source_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.program_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.program_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.admitted_program_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.admitted_program_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.low_program_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.low_program_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.query_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.query_family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.program_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.program_family

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeFamily
