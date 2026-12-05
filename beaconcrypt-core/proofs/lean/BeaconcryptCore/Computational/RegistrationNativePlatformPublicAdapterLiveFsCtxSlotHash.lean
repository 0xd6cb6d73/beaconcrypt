-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotKnown
import BeaconcryptCore.Computational.MldsaSharedAuthentication
import BeaconcryptCore.Computational.PqxdhRecordLiftWorldBudget

/-! Actual public hash callbacks use the literal selected public-hash request, preserving every target and known history and the actual shared cache. Supported replies retain old cache answers and the returned digest without assumptions about distinct addresses or key bytes. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known
open CtxRomAuth AdaptiveCtxReceive

private theorem hash_state_map_apply {A B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

/-- A public hash is a literal CTX public query, with no private key or source evaluator. -/
def hash (bytes : Pqxdh.Bytes) : OracleComp Spec CtxDigest :=
  Spec.query (.inl (.inl (.inr (.inl ((), bytes)))))

/-- Source restoration keeps all histories, adding only the reached public input and actual cache. -/
def afterHash (bytes : Pqxdh.Bytes) (before : AdaptiveCtxDynamicKnownKeys.SourceState)
    (cache : CtxRO.QueryCache) : AdaptiveCtxDynamicKnownKeys.SourceState :=
  { before with selected := ({ before.selected.1 with publicInputs := bytes :: before.selected.1.publicInputs },
      before.selected.2), cache := cache }

/-- The literal public request retains the complete original random-oracle computation in either mode. -/
theorem hash_source (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (bytes : Pqxdh.Bytes) (before : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (source real decode crypto key) (hash bytes)).run before =
      (fun result => (result.1, (before.1, afterHash bytes before.2 result.2))) <$>
        (ctxRandomOracle ((), bytes)).run before.2.cache := by
  rw [hash, simulateQ_spec_query, selected_run]
  cases real
  all_goals simp [AdaptiveCtxDynamicKnownKeys.sourceImpl, AdaptiveCtxSharedModes.localImpl,
    AdaptiveCtxSharedHash.localImpl, AdaptiveCtxSharedReplay.localImpl,
    AdaptiveCtxSharedHash.hashImpl, StateT.run, OracleSpec.query, afterHash, hash_state_map_apply, Functor.map_map]

/-- Every supported callback preserves the original cache and caches its actual returned digest. -/
theorem hash_cached (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (bytes : Pqxdh.Bytes) (before : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : CtxDigest × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (source real decode crypto key) (hash bytes)).run before)) :
    before.2.cache ≤ result.2.2.cache ∧ result.2.2.cache ((), bytes) = some result.1 := by
  rw [hash_source] at supported
  simp only [support_map] at supported
  obtain ⟨inner, reached, rfl⟩ := supported
  exact MldsaSharedAuthentication.query_cached bytes before.2.cache inner reached

/-- The actual original byte-draw bill depends on the exact pre-query cache, including aliases. -/
def hashBill (bytes : Pqxdh.Bytes) (cache : CtxRO.QueryCache) : Nat :=
  if (cache ((), bytes)).isSome then 0 else 64

/-- Source accounting retains the complete hash reply/cache and exact original uniform offset. -/
theorem counted_hash_source (bytes : Pqxdh.Bytes) (cache : CtxRO.QueryCache) (start : Nat) :
    (simulateQ PqxdhRecordLiftWorld.countCoin ((ctxRandomOracle ((), bytes)).run cache)).run start =
      (fun result => (result, start + hashBill bytes cache)) <$>
        (ctxRandomOracle ((), bytes)).run cache := by
  cases found : cache ((), bytes) with
  | some digest =>
      rw [ctxRandomOracle, QueryImpl.withCaching_run_some _ found]
      simp only [simulateQ_pure, StateT.run_pure, map_pure, hashBill, found,
        Option.isSome_some, ite_true, Nat.add_zero]
  | none =>
      rw [ctxRandomOracle, QueryImpl.withCaching_run_none _ found]
      simp only [simulateQ_map, StateT.run_map, uniformSampleImpl_apply]
      rw [PqxdhRecordLiftWorldBudget.sample_fixed_bytes]
      simp only [Functor.map_map, hashBill, found, Option.isSome_none, Bool.false_eq_true, ite_false]


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.hash' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.afterHash' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.afterHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.hash_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.hash_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.hash_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.hash_cached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.hashBill' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.hashBill

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.counted_hash_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.counted_hash_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.hash_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.selected_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.counted_hash_source includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftWorldBudget.sample_fixed_bytes]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.hash excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.compiler,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]
