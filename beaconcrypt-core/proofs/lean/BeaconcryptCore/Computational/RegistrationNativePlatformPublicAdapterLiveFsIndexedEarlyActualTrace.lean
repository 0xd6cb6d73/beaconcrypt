-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
/-! The actual-mode root observer records the same optional reply as the actual private actual trace. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsRootFree
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (ActualState ActualRead)
open RegistrationNativeSecretWord (Word)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
variable (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)

def replies (before : ActualState (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) : Obs := before.2.2.map (·.reply)

/-- A actual root leaf appends the same optional reply to both private observations and the actual trace. -/
theorem root_leaf (request : agreement.RootKdfRequest)
    (before : ActualState (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    (fun result => (result.1.1, (result.2, result.1.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed)
        ((observeRoot (n := n) (source := source) (E := E) (KemSK := KemSK) (.inr (.inl request))).run (replies before))).run before =
    (fun result => (result.1, (result.2, replies result.2))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed
        (.inr (.inl request))).run before := by
  let rootRun : ProbComp (RegistrationNativePlatformPublicAdapterArchivalRootService.Spec.Range request ×
      ActualState (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :=
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual setup
      (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient) selected pairs publicKey challenge candidate
      (.inr request)).run before
  by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request
  · simp [observeRoot, rootQuery, RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actualTrace, replies, StateT.run, fixed]
    change _ <$> ((fun result => ((result.1, replies before ++ [result.1]), result.2)) <$>
      rootRun) = _
    simp [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actualTrace, replies, StateT.run, fixed, Functor.map_map, rootRun]
  · simp [observeRoot, rootQuery, RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actualTrace, replies, StateT.run, fixed]
    change _ <$> ((fun result => ((result.1, replies before), result.2)) <$>
      rootRun) = _
    simp [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actualTrace, replies, StateT.run, fixed, Functor.map_map, rootRun]


def IsActualRoot : (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inr (.inl _) => True
  | _ => False

/-- Every non-root word leaf preserves the full prior sequence of root replies. -/
theorem nonroot_frame
    (query : (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (notRoot : ¬ IsActualRoot query)
    (before : ActualState (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (result : (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query ×
      ActualState (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed query).run before)) :
    replies result.2 = replies before := by
  rcases query with (ambientQuery | (poolQuery | key)) | (rootQuery | hmacQuery)
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run,
      support_map, Set.mem_image] at supported
    obtain ⟨actual, _, same⟩ := supported
    cases same
    rfl
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actualTrace, StateT.run,
      support_map, Set.mem_image] at supported
    obtain ⟨actual, _, same⟩ := supported
    cases same
    rfl
  · cases exposed with
    | false =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
        RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.actual, Bool.false_eq_true, ite_false,
        StateT.run_lift, bind_pure_comp, support_map, Set.mem_image] at supported
      obtain ⟨actual, _, same⟩ := supported
      cases same
      rfl
    | true =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
        RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.actual, ite_true,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actualTrace, StateT.run,
        support_map, Set.mem_image] at supported
      obtain ⟨actual, _, same⟩ := supported
      cases same
      rfl
  · exact False.elim (notRoot trivial)
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    cases supported
    rfl

private theorem observe_nonroot
    (query : (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (notRoot : ¬ IsActualRoot query) (past : Obs) :
    (observeRoot query).run past = (fun reply => (reply, past)) <$> ((RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query query : OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) _) := by
  rcases query with (ambientQuery | kernelQuery) | (rootQuery | hmacQuery)
  · simp [observeRoot, StateT.run, bind_pure_comp]
  · simp [observeRoot, StateT.run, bind_pure_comp]
  · exact False.elim (notRoot trivial)
  · simp [observeRoot, StateT.run, bind_pure_comp]

/-- On non-root leaves the observed program and the complete actual trace remain coupled. -/
theorem nonroot_leaf
    (query : (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (notRoot : ¬ IsActualRoot query)
    (before : ActualState (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    (fun result => (result.1.1, (result.2, result.1.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed)
        ((observeRoot query).run (replies before))).run before =
    (fun result => (result.1, (result.2, replies result.2))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed query).run before := by
  rw [observe_nonroot query notRoot, simulateQ_map, simulateQ_spec_query, StateT.run_map]
  simp only [Functor.map_map]
  simp only [map_eq_bind_pure_comp]
  apply bind_congr_of_forall_mem_support
  intro result supported
  have same := nonroot_frame setup ambient selected pairs publicKey challenge candidate exposed query notRoot before result supported
  simp only [Function.comp_def]
  rw [same]

/-- Every word leaf keeps private observation and actual-trace replies synchronized. -/
theorem query_coupled
    (query : (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : ActualState (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    (fun result => (result.1.1, (result.2, result.1.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed)
        ((observeRoot query).run (replies before))).run before =
    (fun result => (result.1, (result.2, replies result.2))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed query).run before := by
  rcases query with (ambientQuery | kernelQuery) | (request | hmacQuery)
  · exact nonroot_leaf setup ambient selected pairs publicKey challenge candidate exposed _ (by simp [IsActualRoot]) before
  · exact nonroot_leaf setup ambient selected pairs publicKey challenge candidate exposed _ (by simp [IsActualRoot]) before
  · exact root_leaf setup ambient selected pairs publicKey challenge candidate exposed request before
  · exact nonroot_leaf setup ambient selected pairs publicKey challenge candidate exposed _ (by simp [IsActualRoot]) before

noncomputable def observedSwapped : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
    (StateT (Obs × ActualState (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) ProbComp) :=
  fun query before => (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed)
      ((observeRoot query).run before.1)).run before.2

def projectSwapped (before : ActualState (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    Obs × ActualState (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK) := (replies before, before)

/-- Whole observed actual programs compose through the actual actual interpreter without changing its source execution. -/
theorem observed_program {Value : Type} (work : OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (past : Obs) (before : ActualState (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed)
      ((simulateQ observeRoot work).run past)).run before =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ (observedSwapped setup ambient selected pairs publicKey challenge candidate exposed) work).run (past, before) := by
  apply simulateQ_StateT_StateT_compose observeRoot _ (observedSwapped setup ambient selected pairs publicKey challenge candidate exposed)
  intro query observation native
  simp only [observedSwapped, StateT.run, Functor.map_map]
  change _ = id <$> _
  rw [id_map]

/-- Every adaptive actual program keeps its observed replies equal to the full actual-trace replies. -/
theorem trace_program {Value : Type} (work : OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : ActualState (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    Prod.map id projectSwapped <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed) work).run before =
      (simulateQ (observedSwapped setup ambient selected pairs publicKey challenge candidate exposed) work).run (projectSwapped before) := by
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ projectSwapped _ work before
  intro query current
  change (fun result => (result.1, (replies result.2, result.2))) <$>
    (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed query).run current = _
  have same := (query_coupled setup ambient selected pairs publicKey challenge candidate exposed query current).symm
  have mapped := congrArg (fun result => (fun r => (r.1, (r.2.2, r.2.1))) <$> result) same
  simpa only [Functor.map_map, Function.comp_def, projectSwapped, observedSwapped, StateT.run] using mapped

/-- The complete word callback observes exactly the root replies stored by its actual actual execution. -/
theorem trace_observer {Value : Type} (work : OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : ActualState (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed)
      ((simulateQ observeRoot work).run (replies before))).run before =
      (fun result => ((result.1, replies result.2), result.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed) work).run before := by
  rw [observed_program]
  change (fun result => ((result.1, result.2.1), result.2.2)) <$>
    (simulateQ (observedSwapped setup ambient selected pairs publicKey challenge candidate exposed) work).run (projectSwapped before) = _
  rw [← trace_program]
  simp only [Functor.map_map]
  rfl

private theorem query_prefix (query : (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (earlier past : Obs) :
    Prod.map id (fun obs => earlier ++ obs) <$> (observeRoot query).run past =
      (observeRoot query).run (earlier ++ past) := by
  rcases query with (ambientQuery | kernelQuery) | (request | hmacQuery)
  · simp [observeRoot, StateT.run, Functor.map_map]
  · simp [observeRoot, StateT.run, Functor.map_map]
  · by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request <;>
      simp [observeRoot, rootQuery, StateT.run, Functor.map_map, fixed, List.append_assoc]
  · simp [observeRoot, StateT.run, Functor.map_map]

private theorem program_prefix {Value : Type} (work : OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (earlier past : Obs) :
    Prod.map id (fun obs => earlier ++ obs) <$> (simulateQ observeRoot work).run past =
      (simulateQ observeRoot work).run (earlier ++ past) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq observeRoot observeRoot (fun obs => earlier ++ obs)
    (fun query state => query_prefix query earlier state) work past

/-- Empty-start word observation is the newly appended suffix of the same execution's trace replies. -/
theorem new_replies {Value : Type} (work : OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : ActualState (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed)
      ((simulateQ observeRoot work).run [])).run before =
      (fun result => ((result.1, (replies result.2).drop (replies before).length), result.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed) work).run before := by
  have prefixed := program_prefix work (replies before) []
  simp only [List.append_nil] at prefixed
  have executed := congrArg (fun program => (simulateQ
    (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed) program).run before) prefixed
  simp only [simulateQ_map, StateT.run_map] at executed
  rw [trace_observer] at executed
  have stripped := congrArg (fun program => (fun result => ((result.1.1, result.1.2.drop (replies before).length), result.2)) <$> program) executed
  simp only [Functor.map_map, Prod.map, id_eq, List.drop_append_length, Prod.eta] at stripped
  change id <$> _ = _ at stripped
  rw [id_map] at stripped
  exact stripped
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.replies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.replies

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.root_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.root_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.IsActualRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.IsActualRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.nonroot_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.nonroot_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.nonroot_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.nonroot_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.query_coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.query_coupled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.observedSwapped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.observedSwapped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.projectSwapped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.projectSwapped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.observed_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.observed_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.trace_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.trace_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.trace_observer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.trace_observer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.new_replies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.new_replies
