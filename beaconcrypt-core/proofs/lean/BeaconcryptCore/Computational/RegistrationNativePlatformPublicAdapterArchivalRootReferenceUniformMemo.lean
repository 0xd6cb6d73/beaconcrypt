-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram
/-! Persistent root references require repeated symbolic keys to retain the same root. This concrete service factors the actual changed-root interpreter by the existing Key: literals use fixed source HMAC and atoms share the existing memoized root oracle. Root values and the cache remain private source data, not primitive-observer inputs. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo
open RegistrationNativeSecretWord (Key Word)
open PqxdhSecretInputKdf
open PqxdhCorrelatedExpand (RootOracle)
open PqxdhCorrelatedExpandHybrid (uniformImpl)

abbrev RootValue := Std.Array U8 32#usize

abbrev Spec := Key →ₒ RootValue

def message (key : Key) : PqxdhCorrelatedExtractFamily.Message :=
  ⟨key.head.toList.drop 32, by simp⟩

noncomputable def root (hmac : HmacSha512) : QueryImpl Spec (StateT RootOracle.QueryCache ProbComp) := fun key =>
  match key.word with
  | .literal value => pure (PqxdhRootTableInitialization.rootArray
      (expandRoot hmac (extract hmac (key.head.toList ++ value.toList))))
  | .atom => PqxdhRootTableInitialization.rootArray <$> RootOracle.randomOracle (message key)

/-- Actual changed-root requests use this same symbolic-key service on admitted inputs and retain the original refusal on every other request. -/
theorem word_root (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word) :
    RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root hmac (request, word) =
      if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request then
        core.option.Option.Some <$> root hmac (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word)
      else pure core.option.Option.None := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · cases word <;> simp only [RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root,
      RegistrationNativePlatformPublicAdapterArchivalWordExpand.root, admitted, ite_true,
      simulateQ_pure, simulateQ_map, simulateQ_spec_query, uniformImpl, QueryImpl.add_apply_inr,
      root, RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key, message,
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message, List.Vector.toList_mk, map_pure, Functor.map_map]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root,
      RegistrationNativePlatformPublicAdapterArchivalWordExpand.root, admitted, ite_false, simulateQ_pure]

/-- An actual cached opaque root returns the same root and entire unchanged cache without another draw. -/
theorem atom_hit (hmac : HmacSha512) (key : Key) (atom : key.word = .atom)
    (cache : RootOracle.QueryCache) (value : RootOutput) (cached : cache (message key) = some value) :
    (root hmac key).run cache = pure (PqxdhRootTableInitialization.rootArray value, cache) := by
  simp only [root, atom, StateT.run_map, OracleSpec.randomOracle,
    QueryImpl.withCaching_run_some _ cached, map_pure]

/-- An actual opaque-root cache miss samples one 32-byte root and records it in the same persistent cache. -/
theorem atom_miss (hmac : HmacSha512) (key : Key) (atom : key.word = .atom)
    (cache : RootOracle.QueryCache) (missing : cache (message key) = none) :
    (root hmac key).run cache = (do
      let value ← $ᵗ RootOutput
      pure (PqxdhRootTableInitialization.rootArray value, cache.cacheQuery (message key) value)) := by
  simp only [root, atom, StateT.run_map, OracleSpec.randomOracle,
    QueryImpl.withCaching_run_none _ missing]
  simp only [uniformSampleImpl, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]

def Known (hmac : HmacSha512) (cache : RootOracle.QueryCache) (key : Key) (value : RootValue) : Prop :=
  match key.word with
  | .literal literal => value = PqxdhRootTableInitialization.rootArray
      (expandRoot hmac (extract hmac (key.head.toList ++ literal.toList)))
  | .atom => ∃ original, cache (message key) = some original ∧ value = PqxdhRootTableInitialization.rootArray original

/-- Every concrete root-service result is recorded by its same symbolic key in the actual resulting memo state. -/
theorem root_known (hmac : HmacSha512) (key : Key) (before : RootOracle.QueryCache)
    (result : RootValue × RootOracle.QueryCache)
    (supported : result ∈ support ((root hmac key).run before)) : Known hmac result.2 key result.1 := by
  cases kind : key.word with
  | literal literal =>
    simp only [root, kind, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    simp only [Known, kind]
  | atom =>
    cases found : before (message key) with
    | some value =>
      rw [atom_hit hmac key kind before value found, mem_support_pure_iff] at supported
      cases supported
      simp only [Known, kind]
      exact ⟨value, found, rfl⟩
    | none =>
      rw [atom_miss hmac key kind before found] at supported
      simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
      obtain ⟨value, _sampled, same⟩ := supported
      cases same
      simp only [Known, kind]
      exact ⟨value, QueryCache.cacheQuery_self before (message key) value, rfl⟩

def Extends (before after : RootOracle.QueryCache) : Prop :=
  ∀ query value, before query = some value → after query = some value

/-- Every literal or opaque root query preserves all earlier cache bindings, including aliases and repeated queries. -/
theorem root_cache (hmac : HmacSha512) (key : Key) (before : RootOracle.QueryCache)
    (result : RootValue × RootOracle.QueryCache)
    (supported : result ∈ support ((root hmac key).run before)) : Extends before result.2 := by
  cases kind : key.word with
  | literal literal =>
    simp only [root, kind, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact fun _ _ cached => cached
  | atom =>
    cases found : before (message key) with
    | some value =>
      rw [atom_hit hmac key kind before value found, mem_support_pure_iff] at supported
      cases supported
      exact fun _ _ cached => cached
    | none =>
      rw [atom_miss hmac key kind before found] at supported
      simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
      obtain ⟨value, _sampled, same⟩ := supported
      cases same
      intro query original cached
      by_cases equal : query = message key
      · rw [equal, found] at cached
        cases cached
      · exact (QueryCache.cacheQuery_of_ne before value equal).trans cached

/-- Extending the concrete memo preserves the actual value of every previously recorded symbolic root. -/
theorem known_keeps (hmac : HmacSha512) (before after : RootOracle.QueryCache)
    (key : Key) (value : RootValue) (known : Known hmac before key value) (extended : Extends before after) :
    Known hmac after key value := by
  cases kind : key.word with
  | literal literal => simpa only [Known, kind] using known
  | atom =>
    simp only [Known, kind] at known ⊢
    obtain ⟨original, cached, same⟩ := known
    exact ⟨original, extended _ _ cached, same⟩

/-- Every previously recorded key replays its same root and complete cache without drawing or changing any earlier source value. -/
theorem known_reply (hmac : HmacSha512) (cache : RootOracle.QueryCache)
    (key : Key) (value : RootValue) (known : Known hmac cache key value) :
    (root hmac key).run cache = pure (value, cache) := by
  cases kind : key.word with
  | literal literal =>
    simp only [Known, kind] at known
    rw [known]
    simp only [root, kind, StateT.run_pure]
  | atom =>
    simp only [Known, kind] at known
    obtain ⟨original, cached, same⟩ := known
    rw [same]
    exact atom_hit hmac key kind cache original cached

/-- The concrete memo spends at most the same 32 uniform-byte queries; literal HMAC work is deterministic local computation, separate from this coin bill. -/
theorem root_bound (hmac : HmacSha512) (key : Key) (cache : RootOracle.QueryCache) :
    ((root hmac key).run cache).IsTotalQueryBound 32 := by
  cases kind : key.word with
  | literal literal => simp only [root, kind, StateT.run_pure]; trivial
  | atom =>
    cases found : cache (message key) with
    | some value => rw [atom_hit hmac key kind cache value found]; trivial
    | none =>
      rw [atom_miss hmac key kind cache found]
      exact isTotalQueryBound_bind (CtxComputationalSecurity.uniformFixedBytes_isTotalQueryBound 32)
        (fun value => show (pure (PqxdhRootTableInitialization.rootArray value, cache.cacheQuery (message key) value) :
          ProbComp (RootValue × RootOracle.QueryCache)).IsTotalQueryBound 0 from trivial)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.word_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.word_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.atom_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.atom_hit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.atom_miss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.atom_miss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.known_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.known_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.known_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.known_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root_bound
