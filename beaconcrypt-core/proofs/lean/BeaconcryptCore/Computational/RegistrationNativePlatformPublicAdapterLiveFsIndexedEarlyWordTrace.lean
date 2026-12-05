-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
/-! The word-mode root observer records the same optional reply as the actual private word trace. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsRootFree
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (State WordRead)
open RegistrationNativeSecretWord (Word)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
variable (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)

def replies (before : State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) : Obs := before.2.2.map (·.reply)

/-- A word root leaf appends the same optional reply to both private observations and the word trace. -/
theorem root_leaf (request : agreement.RootKdfRequest) (word : Word)
    (before : State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    (fun result => (result.1.1, (result.2, result.1.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)
        ((observeWord (n := n) (source := source) (E := E) (KemSK := KemSK) (.inr (.inl (.inr (request, word))))).run (replies before))).run before =
    (fun result => (result.1, (result.2, replies result.2))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed
        (.inr (.inl (.inr (request, word))))).run before := by
  let rootRun : ProbComp (RegistrationNativePlatformPublicAdapterArchivalRootService.Spec.Range request ×
      State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :=
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic setup
      (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient) selected pairs publicKey challenge candidate
      (.inr (request, word))).run before
  by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request
  · simp [observeWord, wordRootQuery, RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace, replies, StateT.run, fixed]
    change _ <$> ((fun result => ((result.1, replies before ++ [result.1]), result.2)) <$>
      rootRun) = _
    simp [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace, replies, StateT.run, fixed, Functor.map_map, rootRun]
  · simp [observeWord, wordRootQuery, RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace, replies, StateT.run, fixed]
    change _ <$> ((fun result => ((result.1, replies before), result.2)) <$>
      rootRun) = _
    simp [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace, replies, StateT.run, fixed, Functor.map_map, rootRun]


def IsWordRoot : (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inr (.inl (.inr _)) => True
  | _ => False

/-- Every non-root word leaf preserves the full prior sequence of root replies. -/
theorem nonroot_frame
    (query : (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (notRoot : ¬ IsWordRoot query)
    (before : State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (result : (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query ×
      State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed query).run before)) :
    replies result.2 = replies before := by
  rcases query with ambientQuery | (((otherQuery | (poolQuery | key)) | rootQuery) | hmacQuery)
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run,
      support_map, Set.mem_image] at supported
    obtain ⟨actual, _, same⟩ := supported
    cases same
    rfl
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace, StateT.run,
      support_map, Set.mem_image] at supported
    obtain ⟨actual, _, same⟩ := supported
    cases same
    rfl
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace, StateT.run,
      support_map, Set.mem_image] at supported
    obtain ⟨actual, _, same⟩ := supported
    cases same
    rfl
  · cases exposed with
    | false =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
        RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
        RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
        RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic, Bool.false_eq_true, ite_false,
        StateT.run_lift, bind_pure_comp, support_map, Set.mem_image] at supported
      obtain ⟨actual, _, same⟩ := supported
      cases same
      rfl
    | true =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
        RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
        RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
        RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic, ite_true,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace, StateT.run,
        support_map, Set.mem_image] at supported
      obtain ⟨actual, _, same⟩ := supported
      cases same
      rfl
  · exact False.elim (notRoot trivial)
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    cases supported
    rfl

private theorem observe_nonroot
    (query : (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (notRoot : ¬ IsWordRoot query) (past : Obs) :
    (observeWord query).run past = (fun reply => (reply, past)) <$> ((WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query query : OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) _) := by
  rcases query with ambientQuery | ((kernelQuery | rootQuery) | hmacQuery)
  · simp [observeWord, StateT.run, bind_pure_comp]
  · simp [observeWord, StateT.run, bind_pure_comp]
  · exact False.elim (notRoot trivial)
  · simp [observeWord, StateT.run, bind_pure_comp]

/-- On non-root leaves the observed program and the complete word trace remain coupled. -/
theorem nonroot_leaf
    (query : (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (notRoot : ¬ IsWordRoot query)
    (before : State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    (fun result => (result.1.1, (result.2, result.1.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)
        ((observeWord query).run (replies before))).run before =
    (fun result => (result.1, (result.2, replies result.2))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed query).run before := by
  rw [observe_nonroot query notRoot, simulateQ_map, simulateQ_spec_query, StateT.run_map]
  simp only [Functor.map_map]
  simp only [map_eq_bind_pure_comp]
  apply bind_congr_of_forall_mem_support
  intro result supported
  have same := nonroot_frame setup ambient selected pairs publicKey challenge candidate exposed query notRoot before result supported
  simp only [Function.comp_def]
  rw [same]

/-- Every word leaf keeps private observation and word-trace replies synchronized. -/
theorem query_coupled
    (query : (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    (fun result => (result.1.1, (result.2, result.1.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)
        ((observeWord query).run (replies before))).run before =
    (fun result => (result.1, (result.2, replies result.2))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed query).run before := by
  rcases query with ambientQuery | ((kernelQuery | ⟨request, word⟩) | hmacQuery)
  · exact nonroot_leaf setup ambient selected pairs publicKey challenge candidate exposed _ (by simp [IsWordRoot]) before
  · exact nonroot_leaf setup ambient selected pairs publicKey challenge candidate exposed _ (by simp [IsWordRoot]) before
  · exact root_leaf setup ambient selected pairs publicKey challenge candidate exposed request word before
  · exact nonroot_leaf setup ambient selected pairs publicKey challenge candidate exposed _ (by simp [IsWordRoot]) before

noncomputable def observedSwapped : QueryImpl (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
    (StateT (Obs × State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) ProbComp) :=
  fun query before => (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)
      ((observeWord query).run before.1)).run before.2

def projectSwapped (before : State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    Obs × State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK) := (replies before, before)

/-- Whole observed word programs compose through the actual word interpreter without changing its source execution. -/
theorem observed_program {Value : Type} (work : OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (past : Obs) (before : State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)
      ((simulateQ observeWord work).run past)).run before =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ (observedSwapped setup ambient selected pairs publicKey challenge candidate exposed) work).run (past, before) := by
  apply simulateQ_StateT_StateT_compose observeWord _ (observedSwapped setup ambient selected pairs publicKey challenge candidate exposed)
  intro query observation native
  simp only [observedSwapped, StateT.run, Functor.map_map]
  change _ = id <$> _
  rw [id_map]

/-- Every adaptive word program keeps its observed replies equal to the full word-trace replies. -/
theorem trace_program {Value : Type} (work : OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    Prod.map id projectSwapped <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed) work).run before =
      (simulateQ (observedSwapped setup ambient selected pairs publicKey challenge candidate exposed) work).run (projectSwapped before) := by
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ projectSwapped _ work before
  intro query current
  change (fun result => (result.1, (replies result.2, result.2))) <$>
    (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed query).run current = _
  have same := (query_coupled setup ambient selected pairs publicKey challenge candidate exposed query current).symm
  have mapped := congrArg (fun result => (fun r => (r.1, (r.2.2, r.2.1))) <$> result) same
  simpa only [Functor.map_map, Function.comp_def, projectSwapped, observedSwapped, StateT.run] using mapped

/-- The complete word callback observes exactly the root replies stored by its actual word execution. -/
theorem trace_observer {Value : Type} (work : OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)
      ((simulateQ observeWord work).run (replies before))).run before =
      (fun result => ((result.1, replies result.2), result.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed) work).run before := by
  rw [observed_program]
  change (fun result => ((result.1, result.2.1), result.2.2)) <$>
    (simulateQ (observedSwapped setup ambient selected pairs publicKey challenge candidate exposed) work).run (projectSwapped before) = _
  rw [← trace_program]
  simp only [Functor.map_map]
  rfl

private theorem query_prefix (query : (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (earlier past : Obs) :
    Prod.map id (fun obs => earlier ++ obs) <$> (observeWord query).run past =
      (observeWord query).run (earlier ++ past) := by
  rcases query with ambientQuery | ((kernelQuery | ⟨request, word⟩) | hmacQuery)
  · simp [observeWord, StateT.run, Functor.map_map]
  · simp [observeWord, StateT.run, Functor.map_map]
  · by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request <;>
      simp [observeWord, wordRootQuery, StateT.run, Functor.map_map, fixed, List.append_assoc]
  · simp [observeWord, StateT.run, Functor.map_map]

private theorem program_prefix {Value : Type} (work : OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (earlier past : Obs) :
    Prod.map id (fun obs => earlier ++ obs) <$> (simulateQ observeWord work).run past =
      (simulateQ observeWord work).run (earlier ++ past) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq observeWord observeWord (fun obs => earlier ++ obs)
    (fun query state => query_prefix query earlier state) work past

/-- Empty-start word observation is the newly appended suffix of the same execution's trace replies. -/
theorem new_replies {Value : Type} (work : OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)
      ((simulateQ observeWord work).run [])).run before =
      (fun result => ((result.1, (replies result.2).drop (replies before).length), result.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed) work).run before := by
  have prefixed := program_prefix work (replies before) []
  simp only [List.append_nil] at prefixed
  have executed := congrArg (fun program => (simulateQ
    (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed) program).run before) prefixed
  simp only [simulateQ_map, StateT.run_map] at executed
  rw [trace_observer] at executed
  have stripped := congrArg (fun program => (fun result => ((result.1.1, result.1.2.drop (replies before).length), result.2)) <$> program) executed
  simp only [Functor.map_map, Prod.map, id_eq, List.drop_append_length, Prod.eta] at stripped
  change id <$> _ = _ at stripped
  rw [id_map] at stripped
  exact stripped
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.replies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.replies

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.root_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.root_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.IsWordRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.IsWordRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.nonroot_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.nonroot_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.nonroot_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.nonroot_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.query_coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.query_coupled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.observedSwapped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.observedSwapped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.projectSwapped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.projectSwapped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.observed_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.observed_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.trace_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.trace_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.trace_observer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.trace_observer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.new_replies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.new_replies
