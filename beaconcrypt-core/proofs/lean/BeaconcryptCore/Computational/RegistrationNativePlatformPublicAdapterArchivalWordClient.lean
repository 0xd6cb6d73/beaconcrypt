-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds
/-! The exact complete archival first/capture/normalized-reveal/post client compiles into a candidate-free Word AST. The same original boundary scalar capture and actual post coin/hash/HMAC interface remain in the reduction value. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordClient
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal disclose)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev WordSpec := RegistrationNativePlatformPublicAdapterArchivalWordTyped.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev ActualSpec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev LowSpec := RegistrationNativePlatformPublicAdapterLowSpec.Spec
abbrev PostSpec := RegistrationNativePlatformPublicAdapterArchivalPost.Spec
abbrev GetSpec := Unit →ₒ RegistrationNativeKemServerState.State n source
abbrev Spec := LowSpec + (GetSpec (n := n) (source := source) + PostSpec)

private theorem post_literal (setup : PqxdhServerAuthExperiment.Setup base KemSK) (query : PostSpec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalRootClient.post (n := n) (source := source) (E := E) setup query).AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (E := E) (KemSK := KemSK)) := by
  cases query with
  | inl coin =>
    simp [RegistrationNativePlatformPublicAdapterArchivalRootClient.post,
      RegistrationNativePlatformPublicAdapterArchivalKemPost.free, RegistrationNativeKemBeaconCompiler.trusted,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]
  | inr query =>
    cases query <;> simp [RegistrationNativePlatformPublicAdapterArchivalRootClient.post,
      RegistrationNativePlatformPublicAdapterArchivalKemPost.free, RegistrationNativeKemBeaconCompiler.trusted,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]

noncomputable def word (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks) :
    QueryImpl (Spec (n := n) (source := source)) (OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)))
  | .inl query => RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks query
  | .inr (.inl _) => RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (.inl .get)
  | .inr (.inr query) => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile
      (RegistrationNativePlatformPublicAdapterArchivalRootClient.post setup query) (post_literal setup query)

noncomputable def actual (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks) :
    QueryImpl (Spec (n := n) (source := source)) (OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)))
  | .inl query => RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks query
  | .inr (.inl _) => RegistrationNativePlatformPublicAdapterArchivalRootClient.get
  | .inr (.inr query) => RegistrationNativePlatformPublicAdapterArchivalRootClient.post setup query

noncomputable def annotated (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) :
    QueryImpl LowSpec (StateT Archive (OracleComp (Spec (n := n) (source := source)))) := fun query past => do
  let before ← (Spec (n := n) (source := source)).query (.inr (.inl ()))
  let reply ← (Spec (n := n) (source := source)).query (.inl query)
  let after ← (Spec (n := n) (source := source)).query (.inr (.inl ()))
  pure (reply, past ++ RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created before ++
    (RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created after ++
      RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral after))

private theorem annotated_actual (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (query : LowSpec.Domain) (past : Archive) :
    simulateQ (actual (E := E) setup checks) ((annotated (n := n) (source := source) created query).run past) =
      (RegistrationNativePlatformPublicAdapterArchivalRootClient.annotated setup checks created query).run past := by
  simp only [annotated, RegistrationNativePlatformPublicAdapterArchivalRootClient.annotated, StateT.run,
    simulateQ_bind, simulateQ_spec_query, actual, simulateQ_pure]
  rfl

/-- The analysis template preserves the exact original low callback boundary capture, including full earlier/current classical fields and actual generated ephemeral entries. -/
theorem annotated_program_actual (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (first : OracleComp LowSpec Value) (past : Archive) :
    simulateQ (actual (E := E) setup checks) ((simulateQ (annotated (n := n) (source := source) created) first).run past) =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootClient.annotated setup checks created) first).run past :=
  simulateQ_StateT_compose (annotated created) (actual setup checks)
    (RegistrationNativePlatformPublicAdapterArchivalRootClient.annotated setup checks created)
    (annotated_actual setup checks created) first past

noncomputable def post : QueryImpl PostSpec (OracleComp (Spec (n := n) (source := source))) :=
  fun query => (Spec (n := n) (source := source)).query (.inr (.inr query))

private theorem post_actual (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp PostSpec Value) :
    simulateQ (actual (n := n) (source := source) (E := E) setup checks) (simulateQ post work) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootClient.post setup) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp only [simulateQ_bind, simulateQ_spec_query, post, actual, ih]

noncomputable def program (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (initial : RegistrationNativeKemServerState.State n source) (past : Archive) (first : OracleComp LowSpec Value)
    (after : RustM Value → Reveal → OracleComp PostSpec Bool) : OracleComp (Spec (n := n) (source := source)) Bool := do
  let result ← (simulateQ (annotated created) first).run past
  let terminal ← (Spec (n := n) (source := source)).query (.inr (.inl ()))
  simulateQ post (after (.ok result.1) (disclose
    (RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created initial ++ result.2 ++
      RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created terminal)))

/-- The complete template is exactly the actual original first/capture/normalized Finset reveal/post source client; no archive membership or observer correspondence premise is supplied. -/
theorem program_actual (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (initial : RegistrationNativeKemServerState.State n source)
    (past : Archive) (first : OracleComp LowSpec Value) (after : RustM Value → Reveal → OracleComp PostSpec Bool) :
    simulateQ (actual (E := E) setup checks) (program created initial past first after) =
      RegistrationNativePlatformPublicAdapterArchivalRootClient.client setup checks created initial past first after := by
  simp only [program, RegistrationNativePlatformPublicAdapterArchivalRootClient.client,
    simulateQ_bind, simulateQ_spec_query, actual, annotated_program_actual, post_actual]
  rfl

/-- Each template operation retains its actual complete low callback or native/post service under the full Word root-trace projection. -/
theorem query_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (query : (Spec (n := n) (source := source)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (word setup checks query)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (actual setup checks query)).run (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  rcases query with lowQuery | (getQuery | postQuery)
  · exact RegistrationNativePlatformPublicAdapterArchivalWordTyped.low_source setup ambient selected pairs publicKey challenge candidate checks lowQuery before
  · exact RegistrationNativePlatformPublicAdapterArchivalWordAmbient.query setup ambient selected pairs publicKey challenge candidate (.inl .get) before
  · exact RegistrationNativePlatformPublicAdapterArchivalWordLiteral.program_source setup ambient selected pairs publicKey challenge candidate
      _ (post_literal setup postQuery) before

noncomputable def client (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (initial : RegistrationNativeKemServerState.State n source)
    (past : Archive) (first : OracleComp LowSpec Value) (after : RustM Value → Reveal → OracleComp PostSpec Bool) :
    OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Bool :=
  simulateQ (word setup checks) (program created initial past first after)

/-- The exact actual first/capture/normalized-reveal/adaptive-post client is the real interpretation of the candidate-free Word client, preserving all Native/platform/Early and original-root trace state without a whole-source or reveal premise. -/
theorem client_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (initial : RegistrationNativeKemServerState.State n source)
    (past : Archive) (first : OracleComp LowSpec Value) (after : RustM Value → Reveal → OracleComp PostSpec Bool)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (client setup checks created initial past first after)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootClient.client setup checks created initial past first after)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  have same := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate ∘ₛ word setup checks)
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate ∘ₛ actual setup checks)
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate)
    (query_source setup ambient selected pairs publicKey challenge candidate checks) (program created initial past first after) before
  simpa only [client, QueryImpl.simulateQ_compose, program_actual] using same

private theorem word_admitted (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : (Spec (n := n) (source := source)).Domain) :
    (word (n := n) (source := source) (E := E) setup checks query).AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.Admitted (KemSK := KemSK)) := by
  rcases query with lowQuery | (getQuery | postQuery)
  · simpa only [word, simulateQ_spec_query] using RegistrationNativePlatformPublicAdapterArchivalWordAdmission.low_program_admitted
      (n := n) (source := source) (E := E) setup checks (LowSpec.query lowQuery)
  · simp [word, RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
      RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.Admitted]
  · exact RegistrationNativePlatformPublicAdapterArchivalWordAdmission.literal_admitted _ _

private theorem compiled_admitted (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp (Spec (n := n) (source := source)) Value) :
    (simulateQ (word (n := n) (source := source) (E := E) setup checks) work).AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.Admitted (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind (word_admitted setup checks query) ih

/-- Complete exact archival capture/reveal/post compilation has internally established source root-input admission. -/
theorem client_admitted (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (initial : RegistrationNativeKemServerState.State n source)
    (past : Archive) (first : OracleComp LowSpec Value) (after : RustM Value → Reveal → OracleComp PostSpec Bool) :
    (client (E := E) setup checks created initial past first after).AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.Admitted (KemSK := KemSK)) :=
  compiled_admitted setup checks _

def Counted : (Spec (n := n) (source := source)).Domain → Prop
  | .inl _ => True
  | .inr _ => False
instance : DecidablePred (Counted (n := n) (source := source))
  | .inl _ => inferInstanceAs (Decidable True)
  | .inr _ => inferInstanceAs (Decidable False)

private theorem word_roots (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : (Spec (n := n) (source := source)).Domain) :
    (word (n := n) (source := source) (E := E) setup checks query).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery (KemSK := KemSK))
        (if Counted (n := n) (source := source) query then 1 else 0) := by
  rcases query with lowQuery | (getQuery | postQuery)
  · simpa only [word, Counted, ite_true, simulateQ_spec_query] using RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.low_program_bound
      (n := n) (source := source) (E := E) setup checks (LowSpec.query lowQuery) 1
      (by simp [IsTotalQueryBound, isQueryBound_query_iff])
  · simp [word, RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
      RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery, Counted, isQueryBoundP_query_iff]
  · exact RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.literal_zero _ _

private theorem annotated_counted (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (query : LowSpec.Domain) (past : Archive) :
    ((annotated (n := n) (source := source) created query).run past).IsQueryBoundP (Counted (n := n) (source := source)) 1 := by
  simp [annotated, StateT.run, Counted, isQueryBoundP_query_bind_iff]

private theorem annotated_program_counted (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (first : OracleComp LowSpec Value)
    (cap : Nat) (bounded : first.IsTotalQueryBound cap) (past : Archive) :
    ((simulateQ (annotated (n := n) (source := source) created) first).run past).IsQueryBoundP (Counted (n := n) (source := source)) cap := by
  have counted := (isQueryBoundP_true_iff first cap).2 bounded
  exact counted.simulateQ_run_of_step (fun query _ state => annotated_counted created query state)
    (fun _ impossible _ => False.elim (impossible trivial)) past

private theorem post_counted (work : OracleComp PostSpec Value) :
    (simulateQ (post (n := n) (source := source)) work).IsQueryBoundP (Counted (n := n) (source := source)) 0 := by
  apply (isQueryBoundP_false work 0).simulateQ_of_step (fun _ impossible => impossible.elim)
  intro query _
  simp [post, Counted, isQueryBoundP_query_iff]

private theorem program_counted (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (initial : RegistrationNativeKemServerState.State n source) (past : Archive) (first : OracleComp LowSpec Value)
    (after : RustM Value → Reveal → OracleComp PostSpec Bool) (cap : Nat) (bounded : first.IsTotalQueryBound cap) :
    (program created initial past first after).IsQueryBoundP (Counted (n := n) (source := source)) cap := by
  unfold program
  rw [← Nat.add_zero cap]
  apply isQueryBoundP_bind (annotated_program_counted created first cap bounded past)
  intro result _
  rw [← Nat.zero_add 0]
  apply isQueryBoundP_bind (n := 0) (m := 0)
  · simp [Counted, isQueryBoundP_query_iff]
  · intro terminal _
    exact post_counted _

/-- Exact capture, normalized reveal and arbitrary adaptive post client add no honest root; the whole reduction's root cap follows only from actual first-phase low callback counts. -/
theorem client_roots (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (initial : RegistrationNativeKemServerState.State n source)
    (past : Archive) (first : OracleComp LowSpec Value) (after : RustM Value → Reveal → OracleComp PostSpec Bool)
    (cap : Nat) (bounded : first.IsTotalQueryBound cap) :
    (client (E := E) setup checks created initial past first after).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery (KemSK := KemSK)) cap := by
  exact (program_counted created initial past first after cap bounded).simulateQ_of_step
    (fun query counted => by simpa only [counted, ite_true] using word_roots (n := n) (source := source) (E := E) setup checks query)
    (fun query uncounted => by simpa only [uncounted, ite_false] using word_roots (n := n) (source := source) (E := E) setup checks query)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordClient.annotated_program_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordClient.annotated_program_actual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordClient.program_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordClient.program_actual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordClient.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordClient.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordClient.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordClient.client_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordClient.client_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordClient.client_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordClient.client_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordClient.client_roots
