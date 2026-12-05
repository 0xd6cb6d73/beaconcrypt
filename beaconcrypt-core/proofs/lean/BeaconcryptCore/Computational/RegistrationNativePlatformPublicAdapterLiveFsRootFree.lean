-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface
/-! Private observation of fixed-label root replies inside one source callback. Erasure applies to callbacks that do not consume the observation; privacy of an adversary-facing client requires a separate lowering proof. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree
variable {n : Nat} {KemSK E Value : Type} {source : RegistrationNativeMldsa.Source}
abbrev RootSpec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev WordSpec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Obs := List (core.option.Option (Array Std.U8 32#usize))

def rootQuery (request : agreement.RootKdfRequest) :
    OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
      (core.option.Option (Array Std.U8 32#usize)) :=
  (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inl request))

def observeRoot : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
    (StateT Obs (OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK))))
  | .inr (.inl request) => fun past => do
      let reply ← rootQuery (n := n) (source := source) (E := E) (KemSK := KemSK) request
      pure (reply, if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request then past ++ [reply] else past)
  | .inl query => fun past => do
      let reply ← (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl query)
      pure (reply, past)
  | .inr (.inr query) => fun past => do
      let reply ← (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inr query))
      pure (reply, past)

/-- Forgetting the private observation forwards exactly the same root-service query and reply. -/
theorem root_query_forget (query : (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (past : Obs) :
    Prod.fst <$> (observeRoot query).run past = (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query query := by
  cases query with
  | inl query => simp only [observeRoot, StateT.run, bind_pure_comp, Functor.map_map]; exact id_map _
  | inr query =>
    cases query with
    | inl request => simp only [observeRoot, rootQuery, StateT.run, bind_pure_comp, Functor.map_map]; exact id_map _
    | inr query => simp only [observeRoot, StateT.run, bind_pure_comp, Functor.map_map]; exact id_map _

/-- Erasing the observation from a whole callback preserves its original query tree and result. -/
theorem root_observe_erase (work : OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) (past : Obs) :
    Prod.fst <$> (simulateQ observeRoot work).run past = work := by
  induction work using OracleComp.inductionOn generalizing past with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    calc
      (do let result ← (observeRoot query).run past
          Prod.fst <$> (simulateQ observeRoot (next result.1)).run result.2) =
          (Prod.fst <$> (observeRoot query).run past) >>= next := by
        simp only [bind_map_left]
        exact bind_congr (fun result => ih result.1 result.2)
      _ = _ := by rw [root_query_forget]

def wordRootQuery (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word) :
    OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
      (core.option.Option (Array Std.U8 32#usize)) :=
  (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inl (.inr (request, word))))

def observeWord : QueryImpl (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
    (StateT Obs (OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK))))
  | .inr (.inl (.inr (request, word))) => fun past => do
      let reply ← wordRootQuery (n := n) (source := source) (E := E) (KemSK := KemSK) request word
      pure (reply, if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request then past ++ [reply] else past)
  | .inl query => fun past => do
      let reply ← (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl query)
      pure (reply, past)
  | .inr (.inl (.inl query)) => fun past => do
      let reply ← (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inl (.inl query)))
      pure (reply, past)
  | .inr (.inr query) => fun past => do
      let reply ← (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inr query))
      pure (reply, past)

/-- Forgetting word observations preserves each exact original word-level query. -/
theorem word_query_forget (query : (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (past : Obs) :
    Prod.fst <$> (observeWord query).run past = (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query query := by
  cases query with
  | inl query => simp only [observeWord, StateT.run, bind_pure_comp, Functor.map_map]; exact id_map _
  | inr query =>
    cases query with
    | inl query =>
      cases query with
      | inl query => simp only [observeWord, StateT.run, bind_pure_comp, Functor.map_map]; exact id_map _
      | inr query =>
        cases query with
        | mk request word => simp only [observeWord, wordRootQuery, StateT.run, bind_pure_comp, Functor.map_map]; exact id_map _
    | inr query => simp only [observeWord, StateT.run, bind_pure_comp, Functor.map_map]; exact id_map _

/-- Erasing a private word observation preserves the entire original callback query tree. -/
theorem word_observe_erase (work : OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) (past : Obs) :
    Prod.fst <$> (simulateQ observeWord work).run past = work := by
  induction work using OracleComp.inductionOn generalizing past with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    calc
      (do let result ← (observeWord query).run past
          Prod.fst <$> (simulateQ observeWord (next result.1)).run result.2) =
          (Prod.fst <$> (observeWord query).run past) >>= next := by
        simp only [bind_map_left]
        exact bind_congr (fun result => ih result.1 result.2)
      _ = _ := by rw [word_query_forget]

/-- Root observation preserves every predicate query bound exactly. -/
theorem root_observe_bound (work : OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (predicate : (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop)
    [DecidablePred predicate] (bound : Nat) (past : Obs) (bounded : work.IsQueryBoundP predicate bound) :
    ((simulateQ observeRoot work).run past).IsQueryBoundP predicate bound := by
  apply (isQueryBoundP_map_iff _ _ _).mp
  rw [root_observe_erase]
  exact bounded

/-- Word observation preserves every predicate query bound exactly. -/
theorem word_observe_bound (work : OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (predicate : (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop)
    [DecidablePred predicate] (bound : Nat) (past : Obs) (bounded : work.IsQueryBoundP predicate bound) :
    ((simulateQ observeWord work).run past).IsQueryBoundP predicate bound := by
  apply (isQueryBoundP_map_iff _ _ _).mp
  rw [word_observe_erase]
  exact bounded
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.root_query_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.root_query_forget
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.root_observe_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.root_observe_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.rootQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.rootQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.wordRootQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.wordRootQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.word_query_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.word_query_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.word_observe_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.word_observe_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.root_observe_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.root_observe_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.word_observe_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree.word_observe_bound
