-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordSource
/-! Couple the reference occurrence to the exact Word-read entry produced by the same root callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativeSecretWord (Word Key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore (State)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace (Trace)

noncomputable def reference (request : agreement.RootKdfRequest) (word : Word) : Option Key :=
  if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request then
    some (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word) else none

noncomputable def entryReference {T KemSK : Type} (entry : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead T KemSK) : Option Key :=
  reference entry.original entry.word

/-- The returned reference is determined by the literal reached request and Word, including refusal. -/
theorem callback_reference (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word)
    (before : State × Trace) (result : Option Key × (State × Trace))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler hmac request word).run before)) :
    result.1 = reference request word := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback, StateT.run,
      admitted, ↓reduceIte, support_map, Set.mem_image] at called
    obtain ⟨draw, _, same⟩ := called
    cases same
    simp [reference, admitted]
  · simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback,
      admitted, ↓reduceIte, mem_support_pure_iff] at called
    cases called
    simp [reference, admitted]

/-- One actual root callback extends the Word-read and private-reference histories at the same position. -/
theorem trace_step {T KemSK : Type} (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word)
    (base : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordBase (T := T) (KemSK := KemSK))
    (history : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead T KemSK))
    (before : State × Trace) (result : Option Key × (State × Trace))
    (paired : history.map entryReference = before.2)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler hmac request word).run before)) :
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace base (.inr (request, word))
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.render (result.1, result.2.1)) history).map entryReference = result.2.2 := by
  have ref := callback_reference hmac request word before result supported
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨actual, _, same⟩ := supported
  cases same
  by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace, fixed, entryReference, paired, ← ref]
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace, fixed, paired]


/-- RootModel consumes the original optional reply; the reference trace remains in its private cache. -/
noncomputable def root (hmac : HmacSha512) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT (State × Trace) ProbComp) :=
  fun (request, word) before =>
    (fun result => (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.render (result.1, result.2.1), result.2)) <$>
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler hmac request word).run before


/-- Dropping only the private memo and occurrence trace gives the exact uniform-root service and cache. -/
theorem root_source (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word) (before : State × Trace) :
    Prod.map id (fun after => after.1.cache) <$> (root hmac (request, word)).run before =
      (RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root hmac (request, word)).run before.1.cache := by
  have source := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_source hmac request word before.1
  simpa only [root, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler, StateT.run,
    Functor.map_map, Prod.map_def, id_eq] using source

open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {I KemSK E P : Type} {baseSpec : OracleSpec I} {n : Nat} {source : RegistrationNativeMldsa.Source}

/-- The actual RootModel root query appends exactly matching Word and reference entries in the same source transition. -/
theorem model_root_pair (setup : PqxdhServerAuthExperiment.Setup baseSpec KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (request : agreement.RootKdfRequest) (word : Word)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace))
    (result : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec.Range (request, word) × RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace))
    (paired : before.1.2.2.map entryReference = before.2.2)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed
      (.inr (.inl (.inr (request, word))))).run before)) :
    result.2.1.2.2.map entryReference = result.2.2.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, root, StateT.run,
    Functor.map_map, support_map, Set.mem_image] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  exact trace_step setup.hmac request word (before.1.1, before.1.2.1) before.1.2.2 before.2 actual paired called



/-- The source projection retains the complete Word/native state and the original root cache. -/
def projectModel (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace)) :=
  (before.1, before.2.1.cache)

theorem model_query_source (setup : PqxdhServerAuthExperiment.Setup baseSpec KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace)) :
    Prod.map id projectModel <$> (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed query).run before =
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
        (RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root setup.hmac) exposed query).run (projectModel before) := by
  rcases query with ambientQuery | ((ordinary | rootQuery) | publicQuery)
  case inr.inl.inr =>
    rcases rootQuery with ⟨request, word⟩
    have sourceEq := root_source setup.hmac request word before.2
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, Functor.map_map,
      Prod.map_def, id_eq, projectModel] at ⊢
    simpa only [StateT.run, Functor.map_map, Prod.map_def, id_eq] using
      congrArg (Functor.map (fun result => (result.1, ((before.1.1, (before.1.2.1,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace (before.1.1, before.1.2.1)
          (.inr (request, word)) result.1 before.1.2.2)), result.2)))) sourceEq
  all_goals simp [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run,
    Functor.map_map, Prod.map_def, projectModel]


/-- All adaptive RootModel programs have the exact uniform-root marginal and preserve complete Word/native state. -/
theorem model_program_source {Value : Type} (setup : PqxdhServerAuthExperiment.Setup baseSpec KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace)) :
    Prod.map id projectModel <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
        (RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root setup.hmac) exposed) work).run (projectModel before) := by
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ projectModel _ work before
  intro query current
  exact model_query_source setup ambient selected pairs publicKey challenge candidate exposed query current


/-- Receipt instrumentation is retained while only the private root observer is projected away. -/
def projectRetained (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace) × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) :=
  (projectModel before.1, before.2)

theorem retained_query_source (setup : PqxdhServerAuthExperiment.Setup baseSpec KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace) × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) :
    Prod.map id projectRetained <$> (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed) query).run before =
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
          (RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root setup.hmac) exposed) query).run (projectRetained before) := by
  have sourceEq := model_query_source setup ambient selected pairs publicKey challenge candidate exposed query before.1
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation, StateT.run, Functor.map_map,
    Prod.map_def, id_eq, projectRetained] at ⊢
  simpa only [StateT.run, Functor.map_map, Prod.map_def, id_eq] using congrArg (Functor.map (fun result =>
    (result.1, (result.2, RegistrationNativePlatformPublicAdapterArchivalWordReceipts.step query result.1 before.2)))) sourceEq

/-- Adaptive receipt-instrumented programs have the same actual uniform-root result, state, and receipt ledger. -/
theorem retained_program_source {Value : Type} (setup : PqxdhServerAuthExperiment.Setup baseSpec KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace) × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) :
    Prod.map id projectRetained <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed)) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
          (RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root setup.hmac) exposed)) work).run (projectRetained before) := by
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ projectRetained _ work before
  intro query current
  exact retained_query_source setup ambient selected pairs publicKey challenge candidate exposed query current

/-- Every actual RootModel query preserves the pointwise same-callback history relation. -/
theorem model_query_pair (setup : PqxdhServerAuthExperiment.Setup baseSpec KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace))
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query ×
      RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace))
    (paired : before.1.2.2.map entryReference = before.2.2)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed query).run before)) :
    result.2.1.2.2.map entryReference = result.2.2.2 := by
  rcases query with ambientQuery | ((ordinary | rootQuery) | publicQuery)
  case inr.inl.inr =>
    rcases rootQuery with ⟨request, word⟩
    exact model_root_pair setup ambient selected pairs publicKey challenge candidate exposed request word before result paired supported
  all_goals
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    have history := RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.query_history
      setup ambient selected pairs publicKey challenge candidate exposed _ before.1 actual called
    simpa [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.advance] using congrArg (List.map entryReference) history |>.trans paired


/-- The same-index Word/reference relation survives arbitrary adaptive actual RootModel programs. -/
theorem model_program_pair {Value : Type} (setup : PqxdhServerAuthExperiment.Setup baseSpec KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace))
    (result : Value × RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace))
    (paired : before.1.2.2.map entryReference = before.2.2)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed) work).run before)) :
    result.2.1.2.2.map entryReference = result.2.2.2 := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed)
    (fun current => current.1.2.2.map entryReference = current.2.2)
    (fun query current prior reached called => model_query_pair setup ambient selected pairs publicKey challenge candidate exposed query current reached prior called)
    work before paired result supported


/-- The actual receipt-instrumented Word program retains the same paired histories and complete receipt state. -/
theorem retained_program_pair {Value : Type} (setup : PqxdhServerAuthExperiment.Setup baseSpec KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace) × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (result : Value × (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace) × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (paired : before.1.1.2.2.map entryReference = before.1.2.2)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed)) work).run before)) :
    result.2.1.1.2.2.map entryReference = result.2.1.2.2 := by
  have erased : (result.1, result.2.1) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed) work).run before.1) := by
    rw [← RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase]
    simp only [support_map, Set.mem_image]
    exact ⟨result, supported, rfl⟩
  exact model_program_pair setup ambient selected pairs publicKey challenge candidate exposed work before.1 (result.1, result.2.1) paired erased

/-- A reference at an index has the corresponding original Word-read at that very index. -/
theorem index_pair {T KemSK : Type} (history : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead T KemSK))
    (refs : Trace) (index : Nat) (key : Key) (paired : history.map entryReference = refs)
    (found : refs[index]? = some (some key)) :
    ∃ entry, history[index]? = some entry ∧ entryReference entry = some key := by
  rw [← paired] at found
  simp only [List.getElem?_map] at found
  cases item : history[index]? with
  | none => simp [item] at found
  | some entry =>
    simp [item] at found
    exact ⟨entry, rfl, found⟩

#guard_full_output_values retained_program_source includes [retained_query_source]
#guard_full_output_values retained_query_source includes [model_query_source, RegistrationNativePlatformPublicAdapterArchivalWordReceipts.step]
#guard_full_output_values model_query_source includes [root_source]
#guard_full_output_values root_source includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_source]
#guard_full_output_values retained_program_pair includes [model_program_pair, RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase]
#guard_full_output_values model_program_pair includes [model_query_pair]
#guard_full_output_values model_query_pair includes [model_root_pair, RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.query_history]
#guard_full_output_values model_root_pair includes [trace_step]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.reference

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.entryReference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.entryReference

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.callback_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.callback_reference

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.trace_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.trace_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.model_root_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.model_root_pair

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.model_query_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.model_query_pair

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.model_program_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.model_program_pair

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.retained_program_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.retained_program_pair

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.index_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.index_pair

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.projectModel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.projectModel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.model_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.model_query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.model_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.model_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.projectRetained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.projectRetained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.retained_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.retained_query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.retained_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.retained_program_source
