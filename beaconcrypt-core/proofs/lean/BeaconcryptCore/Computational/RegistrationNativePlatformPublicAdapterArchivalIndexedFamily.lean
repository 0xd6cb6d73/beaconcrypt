-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate
/-! A public Accept ordinal selects a complete actual callback, rather than the first global getter. All other callbacks retain ordinary encapsulation and selected-ciphertext protection, while one shared persistent correlated Extract family carries the whole normalized archival reveal/post execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := source)
abbrev WordSpec := RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

def exposed (selectedAccept : Nat) : (Spec (n := n) (source := source)).Domain → Bool
  | .inl (ordinal, _) => decide (ordinal = selectedAccept)
  | .inr _ => true

noncomputable def word (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks) :
    QueryImpl (Spec (n := n) (source := source)) (OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK))) :=
  RegistrationNativePlatformPublicAdapterArchivalWordClient.word setup checks ∘ₛ
    RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget

noncomputable def root (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks) :=
  RegistrationNativePlatformPublicAdapterArchivalWordClient.actual (n := n) (source := source) (E := E) setup checks ∘ₛ
    RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget

/-- The actual source callback and post-service AST derives its honest-root shape internally for every ordinal and every reply path. -/
theorem query_admitted (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : (Spec (n := n) (source := source)).Domain) :
    (word (E := E) setup checks query).AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.Admitted (KemSK := KemSK)) := by
  rcases query with ⟨ordinal, lowQuery⟩ | (getQuery | postQuery)
  · simpa only [word, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordClient.word] using
      RegistrationNativePlatformPublicAdapterArchivalWordAdmission.low_program_admitted (n := n) (source := source) (E := E)
        setup checks (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query lowQuery)
  · simp [word, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget,
      RegistrationNativePlatformPublicAdapterArchivalWordClient.word, RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
      RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.Admitted]
  · simp only [word, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, simulateQ_spec_query]
    exact RegistrationNativePlatformPublicAdapterArchivalWordAdmission.literal_admitted _ _


section Execution
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (selectedAccept : Nat)

noncomputable def family : QueryImpl (Spec (n := n) (source := source))
    (StateT (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) (OracleComp PqxdhCorrelatedExtractFamily.FamilySpec)) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.family setup ambient selected pairs publicKey challenge (exposed selectedAccept query))
    (word setup checks query)

noncomputable def real (candidate : MlKemSharedSecret) : QueryImpl (Spec (n := n) (source := source))
    (StateT (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate (exposed selectedAccept query))
    (word setup checks query)

noncomputable def actual (candidate : MlKemSharedSecret) : QueryImpl (Spec (n := n) (source := source))
    (StateT (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualState
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) ProbComp) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate (exposed selectedAccept query))
    (root setup checks query)

/-- The existing correlated Extract challenger realizes each actual indexed callback with its exact honest-root source admission and persistent private root trace. -/
theorem query_real (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (candidate : MlKemSharedSecret)
    (query : (Spec (n := n) (source := source)).Domain) (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
      ((family setup checks ambient selected pairs publicKey challenge selectedAccept query).run before) =
      (real setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run before :=
  RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.admitted_program_real setup correct ambient selected pairs publicKey challenge candidate
    (exposed selectedAccept query) _ (query_admitted setup checks query) before

/-- The selected ordinal chooses an entire actual callback. Both modes retain the literal reply and complete native/platform/pool/root state, including failed and nonmatching getters. -/
theorem query_source (candidate : MlKemSharedSecret)
    (query : (Spec (n := n) (source := source)).Domain) (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (real setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run before =
      (actual setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  rcases query with ⟨ordinal, lowQuery⟩ | (getQuery | postQuery)
  · simpa only [real, actual, word, root, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordClient.word,
      RegistrationNativePlatformPublicAdapterArchivalWordClient.actual, exposed] using
      RegistrationNativePlatformPublicAdapterArchivalWordModeTyped.low_source setup ambient selected pairs publicKey challenge candidate
        (decide (ordinal = selectedAccept)) checks lowQuery before
  · simpa only [real, actual, word, root, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget,
      simulateQ_spec_query, exposed, RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic_selected,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual_selected] using
      RegistrationNativePlatformPublicAdapterArchivalWordClient.query_source setup ambient selected pairs publicKey challenge candidate checks (.inr (.inl getQuery)) before
  · simpa only [real, actual, word, root, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget,
      simulateQ_spec_query, exposed, RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic_selected,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual_selected] using
      RegistrationNativePlatformPublicAdapterArchivalWordClient.query_source setup ambient selected pairs publicKey challenge candidate checks (.inr (.inr postQuery)) before

/-- One persistent family realizes the entire adaptive indexed template, retaining its complete operational/private state. -/
theorem program_real (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (candidate : MlKemSharedSecret)
    (work : OracleComp (Spec (n := n) (source := source)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
      ((simulateQ (family setup checks ambient selected pairs publicKey challenge selectedAccept) work).run before) =
      (simulateQ (real setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run before :=
  simulateQ_StateT_compose (family setup checks ambient selected pairs publicKey challenge selectedAccept)
    (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate) (real setup checks ambient selected pairs publicKey challenge selectedAccept candidate)
    (query_real setup checks ambient selected pairs publicKey challenge selectedAccept correct candidate) work before

/-- Exact ordinal-indexed family transport covers the entire adaptive program and complete source projection, without assuming a caller whole-run equation. -/
theorem program_source (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (candidate : MlKemSharedSecret)
    (work : OracleComp (Spec (n := n) (source := source)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
        ((simulateQ (family setup checks ambient selected pairs publicKey challenge selectedAccept) work).run before) =
      (simulateQ (actual setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  rw [program_real setup checks ambient selected pairs publicKey challenge selectedAccept correct]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ _
    (query_source setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work before

noncomputable def client (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (past : Archive)
    (first : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool) :
    OracleComp PqxdhCorrelatedExtractFamily.FamilySpec Bool := do
  let before ← PqxdhCorrelatedExtractFamily.coins initial
  Prod.fst <$> (simulateQ (family setup checks ambient selected pairs publicKey challenge selectedAccept)
    (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program created before.1.1 past first after)).run before

/-- The constructed adversary carries the exact candidate-independent preparation, complete ordinal-indexed source callbacks, actual normalized archival reveal and adaptive post service. -/
theorem client_real (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (candidate : MlKemSharedSecret)
    (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (past : Archive)
    (first : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
      (client setup checks ambient selected pairs publicKey challenge selectedAccept initial created past first after) = (do
        let before ← initial
        Prod.fst <$> (simulateQ (actual setup checks ambient selected pairs publicKey challenge selectedAccept candidate)
          (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program created before.1.1 past first after)).run
            (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before)) := by
  simp only [client, simulateQ_bind, PqxdhCorrelatedExtractFamily.coins_real, simulateQ_map]
  apply bind_congr
  intro before
  have same := congrArg (Functor.map Prod.fst)
    (program_source setup checks ambient selected pairs publicKey challenge selectedAccept correct candidate
      (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program created before.1.1 past first after) before)
  simpa only [Functor.map_map, Prod.map_def, id_eq] using same

noncomputable def sourceGame (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (past : Archive)
    (first : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool) : ProbComp Bool := do
  let candidate ← $ᵗ MlKemSharedSecret
  let before ← initial
  Prod.fst <$> (simulateQ (actual setup checks ambient selected pairs publicKey challenge selectedAccept candidate)
    (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program created before.1.1 past first after)).run
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before)

/-- The entire actual indexed archival source observation differs from its shared consistent random family by the existing explicit correlated Extract primitive advantage. -/
theorem advantage (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (past : Archive)
    (first : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool) :
    (sourceGame setup checks ambient selected pairs publicKey challenge selectedAccept initial created past first after).boolDistance
      (PqxdhCorrelatedExtractFamily.randomGame (client setup checks ambient selected pairs publicKey challenge selectedAccept initial created past first after)) =
      PqxdhCorrelatedExtractFamily.advantage setup.hmac (client setup checks ambient selected pairs publicKey challenge selectedAccept initial created past first after) := by
  simp only [PqxdhCorrelatedExtractFamily.advantage, PqxdhCorrelatedExtractFamily.realGame,
    client_real setup checks ambient selected pairs publicKey challenge selectedAccept correct, sourceGame]

end Execution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.query_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.query_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.query_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.query_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.program_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.program_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.client_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.client_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.advantage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.advantage

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily
