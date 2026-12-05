-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair
/-! The private memo interprets each same-index Word callback reply, including earlier callbacks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativeSecretWord (Word Key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore (State Valid)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace (Trace Used raw)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair (entryReference root)

def Replies {T KemSK : Type} (history : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead T KemSK)) := history.map (·.reply)

/-- One literal root callback preserves the private interpretation of every earlier reply and adds exactly its own result. -/
theorem trace_step {T KemSK : Type} (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word)
    (base : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordBase (T := T) (KemSK := KemSK))
    (history : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead T KemSK))
    (before : State × Trace) (result : Option Key × (State × Trace))
    (valid : Valid hmac before.1) (used : Used before.1 before.2) (values : Replies history = raw before.1 before.2)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler hmac request word).run before)) :
    Replies (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace base (.inr (request, word))
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.render (result.1, result.2.1)) history) = raw result.2.1 result.2.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  have kept := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_keeps hmac request word before.1 actual valid called
  have stable := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.raw_stable before.1 actual.2 before.2 used
    (fun key present => (kept.2 key present).2)
  by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request
  · have appended : raw actual.2 (before.2 ++ [actual.1]) = raw actual.2 before.2 ++
        [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.render actual] := by
      rcases actual with ⟨reply, memo⟩
      cases reply <;> simp [raw, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.toObs,
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.render]
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace, fixed, ↓reduceIte, Replies,
      List.map_append, List.map_cons, List.map_nil, appended, stable]
    exact congrArg (fun xs => xs ++ [_]) values
  · simpa [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace, fixed] using values.trans stable.symm


open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {I KemSK E P : Type} {baseSpec : OracleSpec I} {n : Nat} {source : RegistrationNativeMldsa.Source}

def Invariant (hmac : HmacSha512)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace)) : Prop :=
  Valid hmac before.2.1 ∧ Used before.2.1 before.2.2 ∧ before.1.2.2.map entryReference = before.2.2 ∧ Replies before.1.2.2 = raw before.2.1 before.2.2


/-- The literal empty Word/reference histories establish coherence for any initial cache and private roots. -/
theorem cold (hmac : HmacSha512)
    (wordBase : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordBase (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache) (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots) :
    Invariant hmac ((wordBase.1, (wordBase.2, [])), (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold cache roots, [])) := by
  simp [Invariant, Valid, Used, RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold,
    Replies, raw, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.toObs]

/-- Every actual model query preserves values and references at the same private callback positions. -/
theorem model_query (setup : PqxdhServerAuthExperiment.Setup baseSpec KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace))
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query × RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace))
    (prior : Invariant setup.hmac before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed query).run before)) : Invariant setup.hmac result.2 := by
  rcases query with ambientQuery | ((ordinary | rootQuery) | publicQuery)
  case inr.inl.inr =>
    rcases rootQuery with ⟨request, word⟩
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, root, StateT.run,
      Functor.map_map, support_map, Set.mem_image] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    have kept := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler_invariant setup.hmac request word before.2 actual prior.1 prior.2.1 called
    exact ⟨kept.1, kept.2,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.trace_step setup.hmac request word (before.1.1, before.1.2.1) before.1.2.2 before.2 actual prior.2.2.1 called,
      trace_step setup.hmac request word (before.1.1, before.1.2.1) before.1.2.2 before.2 actual prior.1 prior.2.1 prior.2.2.2 called⟩
  all_goals
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    have history := RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.query_history
      setup ambient selected pairs publicKey challenge candidate exposed _ before.1 actual called
    simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.advance] at history
    simpa [Invariant, history] using prior



/-- Each actual model query preserves the private value of every earlier referenced root. -/
theorem model_query_keeps (setup : PqxdhServerAuthExperiment.Setup baseSpec KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace))
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query × RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace))
    (prior : Valid setup.hmac before.2.1)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed query).run before)) :
    Valid setup.hmac result.2.2.1 ∧ ∀ key, key ∈ before.2.1.used → key ∈ result.2.2.1.used ∧ result.2.2.1.roots key = before.2.1.roots key := by
  rcases query with ambientQuery | ((ordinary | rootQuery) | publicQuery)
  case inr.inl.inr =>
    rcases rootQuery with ⟨request, word⟩
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, root, StateT.run,
      Functor.map_map, support_map, Set.mem_image] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler, StateT.run,
      support_map, Set.mem_image] at called
    obtain ⟨value, callback, same⟩ := called
    cases same
    exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_keeps setup.hmac request word before.2.1 value prior callback
  all_goals
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨actual, _, same⟩ := supported
    cases same
    exact ⟨prior, fun _ old => ⟨old, rfl⟩⟩

/-- Arbitrary receipt-instrumented model programs preserve exact private reference and reply interpretation. -/
theorem retained_program {Value : Type} (setup : PqxdhServerAuthExperiment.Setup baseSpec KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace) × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (result : Value × (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace) × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (prior : Invariant setup.hmac before.1)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed)) work).run before)) :
    Invariant setup.hmac result.2.1 := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed))
    (fun current => Invariant setup.hmac current.1) ?_ work before prior result supported
  intro query current inv reached called
  have actual := RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed)
    query current reached called
  exact model_query setup ambient selected pairs publicKey challenge candidate exposed query current.1 (reached.1, reached.2.1) inv actual.1


/-- Across arbitrary adaptive receipt-instrumented work, every earlier recorded reference retains the same root value. -/
theorem retained_program_keeps {Value : Type} (setup : PqxdhServerAuthExperiment.Setup baseSpec KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace) × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (result : Value × (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace) × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (prior : Valid setup.hmac before.1.2.1)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed)) work).run before)) :
    Valid setup.hmac result.2.1.2.1 ∧ ∀ key, key ∈ before.1.2.1.used → key ∈ result.2.1.2.1.used ∧ result.2.1.2.1.roots key = before.1.2.1.roots key := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed))
    (fun current => Valid setup.hmac current.1.2.1 ∧ ∀ key, key ∈ before.1.2.1.used → key ∈ current.1.2.1.used ∧ current.1.2.1.roots key = before.1.2.1.roots key)
    ?_ work before ⟨prior, fun _ old => ⟨old, rfl⟩⟩ result supported
  intro query current inv reached called
  have actual := RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed)
    query current reached called
  have kept := model_query_keeps setup ambient selected pairs publicKey challenge candidate exposed query current.1 (reached.1, reached.2.1) inv.1 actual.1
  refine ⟨kept.1, ?_⟩
  intro key old
  have earlier := inv.2 key old
  have later := kept.2 key earlier.1
  exact ⟨later.1, later.2.trans earlier.2⟩


/-- Arbitrary adaptive model work does not alter restoration of any previously stored reference token. -/
theorem retained_program_restore {Value World : Type} (setup : PqxdhServerAuthExperiment.Setup baseSpec KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace) × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (result : Value × (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace) × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (render : World → RegistrationServerRootCompiler.Local n)
    (prior : Valid setup.hmac before.1.2.1)
    (referenced : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced before.1.2.1 store)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed)) work).run before)) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore result.2.1.2.1.roots render store =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore before.1.2.1.roots render store := by
  have kept := retained_program_keeps setup ambient selected pairs publicKey challenge candidate exposed work before result prior supported
  exact RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.restore before.1.2.1 result.2.1.2.1 render store referenced
    (fun key used => (kept.2 key used).2)

#guard_full_output_values retained_program_restore includes [retained_program_keeps, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.restore]
#guard_full_output_values retained_program_keeps includes [model_query_keeps, RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported]
#guard_full_output_values model_query_keeps includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_keeps]
#guard_full_output_values retained_program includes [model_query, RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported]
#guard_full_output_values model_query includes [trace_step, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.trace_step, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler_invariant]
#guard_full_output_values trace_step includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_keeps, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.raw_stable]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.Replies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.Replies

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.trace_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.trace_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.Invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.Invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.model_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.model_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.retained_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.retained_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.cold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.model_query_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.model_query_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.retained_program_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.retained_program_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.retained_program_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.retained_program_restore
