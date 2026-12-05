-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission
/-! The concrete correlated Extract family client retains the exact actual Native/platform state, Early private KEM service and original pre-clear Word root trace. Root instrumentation is private deterministic work; the challenger alone realizes the hidden candidate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient (LocalSpec Spec)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

noncomputable def ordinary (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) :
    QueryImpl (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
      (StateT (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp)
  | .inl query => RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient ambient query
  | .inr (.inl query) => RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient ambient (.inl (.primitive query))
  | .inr (.inr query) => fun before => (fun result => (result.1, (before.1, (result.2, before.2.2)))) <$>
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge (.inr query)).run before.2.1

def update (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) :
    WordState (n := n) (source := source) (P := P) (KemSK := KemSK) →
    (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query →
    WordState (n := n) (source := source) (P := P) (KemSK := KemSK) →
    WordState (n := n) (source := source) (P := P) (KemSK := KemSK) := match query with
  | .inr (.inl (.inr selected)) => fun before reply after =>
      (after.1, (after.2.1, RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace
        (before.1, before.2.1) (.inr selected) reply before.2.2))
  | _ => fun _ _ after => after

def instrument {m : Type → Type} [Monad m]
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))
      (StateT (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) m)) :
    QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))
      (StateT (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) m) := fun query before =>
  (fun result => (result.1, update query before result.1 result.2)) <$> (implementation query).run before

noncomputable def family (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) :=
  instrument (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.implementation setup.hmac
    (ordinary setup ambient selected pairs publicKey challenge))

noncomputable def real (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) :=
  instrument (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.real setup.source setup.hmac
    (ordinary setup ambient selected pairs publicKey challenge) candidate)

/-- Private original-root instrumentation commutes with the real correlated family interpretation and adds no challenger query. -/
theorem query_real (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
      ((family setup ambient selected pairs publicKey challenge query).run before) =
      (real setup ambient selected pairs publicKey challenge candidate query).run before := by
  change simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
    ((fun result => (result.1, update query before result.1 result.2)) <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.implementation setup.hmac
        (ordinary setup ambient selected pairs publicKey challenge) query).run before) =
    (fun result => (result.1, update query before result.1 result.2)) <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.real setup.source setup.hmac
        (ordinary setup ambient selected pairs publicKey challenge) candidate query).run before
  rw [simulateQ_map, RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.query_real setup.source setup.hmac correct]

noncomputable def sourceReal (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) :=
  instrument (RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.sourceReal setup.source setup.hmac
    (ordinary setup ambient selected pairs publicKey challenge) candidate)

/-- The concrete ordinary native/Current and Early services plus private root instrumentation are exactly the actual real Word root-trace provider. -/
theorem source_eq (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) :
    sourceReal setup ambient selected pairs publicKey challenge candidate =
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate := by
  funext query before
  rcases before with ⟨native, early, past⟩
  rcases query with ambientQuery | (((otherQuery | kemQuery) | rootRequest) | publicQuery)
  all_goals simp only [sourceReal, instrument, update,
    RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.sourceReal, ordinary,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.configuration,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other,
    StateT.run, Functor.map_map]
  all_goals rfl

private theorem admitted_query_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (valid : RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.Admitted query) :
    real setup ambient selected pairs publicKey challenge candidate query = sourceReal setup ambient selected pairs publicKey challenge candidate query := by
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
    (candidate : MlKemSharedSecret) (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
      ((simulateQ (family setup ambient selected pairs publicKey challenge) work).run before) =
      (simulateQ (real setup ambient selected pairs publicKey challenge candidate) work).run before :=
  simulateQ_StateT_compose (family setup ambient selected pairs publicKey challenge)
    (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate) (real setup ambient selected pairs publicKey challenge candidate)
    (query_real setup correct ambient selected pairs publicKey challenge candidate) work before

/-- Admitted Word programs retain the literal actual root service and full private trace under real family interpretation; source admission removes fallback internally. -/
theorem admitted_program_real (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (valid : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.Admitted (KemSK := KemSK)))
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
      ((simulateQ (family setup ambient selected pairs publicKey challenge) work).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate) work).run before := by
  rw [program_real setup correct]
  have same : simulateQ (real setup ambient selected pairs publicKey challenge candidate) work =
      simulateQ (sourceReal setup ambient selected pairs publicKey challenge candidate) work := by
    induction work using OracleComp.inductionOn with
    | pure value => rfl
    | query_bind query next ih =>
      have conditions := (allQueriesSatisfy_query_bind_iff _ _ _).mp valid
      simp only [simulateQ_bind, simulateQ_spec_query,
        admitted_query_source setup ambient selected pairs publicKey challenge candidate query conditions.1,
        fun reply => ih reply (conditions.2 reply)]
  rw [same, source_eq]

/-- The complete actual adaptive low source run is the real interpretation of one concrete family client with the same native/platform/Early service and original root trace; its source-root admission is derived internally. -/
theorem low_program_real (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
        ((simulateQ (family setup ambient selected pairs publicKey challenge)
          (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free (n := n) (source := source) (E := E) setup checks) work)).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks) work)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  rw [admitted_program_real setup correct ambient selected pairs publicKey challenge candidate _
    (RegistrationNativePlatformPublicAdapterArchivalWordAdmission.low_program_admitted setup checks work)]
  exact RegistrationNativePlatformPublicAdapterArchivalWordTyped.low_program_source setup ambient selected pairs publicKey challenge candidate checks work before

noncomputable def client (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (checks : PqxdhServerAuthExperiment.Checks) (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (observe : Value → Native (n := n) (source := source) (P := P) → ProbComp Bool) : OracleComp PqxdhCorrelatedExtractFamily.FamilySpec Bool := do
  let before ← PqxdhCorrelatedExtractFamily.coins initial
  let result ← (simulateQ (family setup ambient selected pairs publicKey challenge)
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free (n := n) (source := source) (E := E) setup checks) work)).run before
  PqxdhCorrelatedExtractFamily.coins (observe result.1 result.2.1)

/-- The concrete reduction runs the same candidate-independent preparation and complete adaptive source program, then the same effectful full native observer; the hidden candidate remains in the challenger. -/
theorem client_real (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (observe : Value → Native (n := n) (source := source) (P := P) → ProbComp Bool) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
      (client setup ambient selected pairs publicKey challenge checks work initial observe) = (do
        let before ← initial
        let result ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
          (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks) work)).run
            (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before)
        observe result.1 result.2.1) := by
  simp only [client, simulateQ_bind, PqxdhCorrelatedExtractFamily.coins_real]
  apply bind_congr
  intro before
  have same := congrArg (fun computation => computation >>= fun result => observe result.1 result.2.1)
    (low_program_real setup correct ambient selected pairs publicKey challenge candidate checks work before)
  simpa only [bind_map_left, Prod.map_def, id_eq,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project] using same

noncomputable def sourceGame (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (checks : PqxdhServerAuthExperiment.Checks) (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (observe : Value → Native (n := n) (source := source) (P := P) → ProbComp Bool) : ProbComp Bool := do
  let candidate ← $ᵗ MlKemSharedSecret
  let before ← initial
  let result ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks) work)).run
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before)
  observe result.1 result.2.1

/-- The whole adaptive supplied-candidate source game and consistent random-family game differ by exactly the existing correlated Extract primitive advantage of this concrete sampler/program/effectful observer. -/
theorem advantage (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (checks : PqxdhServerAuthExperiment.Checks) (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (observe : Value → Native (n := n) (source := source) (P := P) → ProbComp Bool) :
    (sourceGame setup ambient selected pairs publicKey challenge checks work initial observe).boolDistance
      (PqxdhCorrelatedExtractFamily.randomGame (client setup ambient selected pairs publicKey challenge checks work initial observe)) =
      PqxdhCorrelatedExtractFamily.advantage setup.hmac (client setup ambient selected pairs publicKey challenge checks work initial observe) := by
  simp only [PqxdhCorrelatedExtractFamily.advantage, PqxdhCorrelatedExtractFamily.realGame,
    client_real setup correct, sourceGame]

/-- Private original-root instrumentation is deterministic and preserves the exact zero/one family-query bill of each source callback. -/
theorem query_family (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ((family setup ambient selected pairs publicKey challenge query).run before).IsQueryBoundP PqxdhCorrelatedExtractQueryBounds.IsFamily
      (if RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery query then 1 else 0) := by
  apply (isQueryBoundP_map_iff _ _ _).2
  exact RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.query_family setup.hmac
    (ordinary setup ambient selected pairs publicKey challenge) query before

/-- Every adaptive actual Word program retains its root-query cap in the explicit correlated Extract family reduction. -/
theorem program_family (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) (cap : Nat)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (bounded : work.IsQueryBoundP (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery (n := n) (source := source) (E := E) (KemSK := KemSK)) cap) :
    ((simulateQ (family setup ambient selected pairs publicKey challenge) work).run before).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsFamily cap :=
  bounded.simulateQ_run_of_step
    (fun query counted state => by simpa only [counted, ite_true] using query_family setup ambient selected pairs publicKey challenge query state)
    (fun query uncounted state => by simpa only [uncounted, ite_false] using query_family setup ambient selected pairs publicKey challenge query state) before

/-- Actual preparation and effectful later observation add their own coins and no family request; the concrete full program carries exactly its root allowance. -/
theorem client_family (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (checks : PqxdhServerAuthExperiment.Checks) (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (observe : Value → Native (n := n) (source := source) (P := P) → ProbComp Bool) (cap : Nat)
    (bounded : (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free (n := n) (source := source) (E := E) setup checks) work).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery (n := n) (source := source) (E := E) (KemSK := KemSK)) cap) :
    (client setup ambient selected pairs publicKey challenge checks work initial observe).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsFamily cap := by
  unfold client
  rw [← Nat.zero_add cap]
  apply isQueryBoundP_bind (PqxdhCorrelatedExtractQueryBounds.coins_family initial)
  intro before _
  rw [← Nat.add_zero cap]
  exact isQueryBoundP_bind (program_family setup ambient selected pairs publicKey challenge _ cap before bounded)
    (fun result _ => PqxdhCorrelatedExtractQueryBounds.coins_family (observe result.1 result.2.1))

/-- The concrete whole-run reduction exposes hidden-candidate32 and random-family64-per-root challenger bills and actual128/64-byte family operands; the whole sampler/observer coin certificate is separate. -/
theorem experiment_bills (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (checks : PqxdhServerAuthExperiment.Checks) (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (observe : Value → Native (n := n) (source := source) (P := P) → ProbComp Bool) (qCoins cap : Nat)
    (coins : (client setup ambient selected pairs publicKey challenge checks work initial observe).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsCoin qCoins)
    (roots : (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free (n := n) (source := source) (E := E) setup checks) work).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery (n := n) (source := source) (E := E) (KemSK := KemSK)) cap) :
    (PqxdhCorrelatedExtractFamily.realGame setup.hmac
      (client setup ambient selected pairs publicKey challenge checks work initial observe)).IsTotalQueryBound (32 + qCoins) ∧
    (PqxdhCorrelatedExtractFamily.randomGame
      (client setup ambient selected pairs publicKey challenge checks work initial observe)).IsTotalQueryBound (qCoins + 64 * cap) ∧
    PqxdhRecordLiftCtxProgramBounds.Weighted
      (fun query => if PqxdhCorrelatedExtractQueryBounds.IsFamily query then 128 else 0)
      (client setup ambient selected pairs publicKey challenge checks work initial observe) (128 * cap) ∧
    PqxdhRecordLiftCtxProgramBounds.Weighted
      (fun query => if PqxdhCorrelatedExtractQueryBounds.IsFamily query then 64 else 0)
      (client setup ambient selected pairs publicKey challenge checks work initial observe) (64 * cap) := by
  have calls := client_family setup ambient selected pairs publicKey challenge checks work initial observe cap roots
  exact ⟨PqxdhCorrelatedExtractQueryBounds.realGame_uniform_bound setup.hmac _ qCoins coins,
    PqxdhCorrelatedExtractQueryBounds.randomGame_uniform_bound _ qCoins cap coins calls,
    PqxdhRecordLiftCtxProgramBounds.weighted_indicator _ 128 _ cap calls,
    PqxdhRecordLiftCtxProgramBounds.weighted_indicator _ 64 _ cap calls⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.query_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.query_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.source_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.source_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.program_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.program_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.admitted_program_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.admitted_program_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.low_program_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.low_program_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.client_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.client_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.advantage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.advantage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.query_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.query_family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.program_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.program_family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.client_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.client_family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.experiment_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.experiment_bills
