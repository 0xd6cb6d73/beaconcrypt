-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsPrimitive
import BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates

/-! Submitted selected-seal bytes add across actual attempts, including rejected nonce replies. A per-seal public payload cap and the seal count give the cumulative product. Typed material calls and representable public slices supply their local byte facts internally; validation's extra bytes are not part of this source bill. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RawCtxSelectedMessageKey (Slot)

/-- Only selected seal requests carry plaintext to the target challenger. -/
def PlaintextFits (maximum : Nat) (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) : Prop :=
  TargetClass SourceSeal query → PlaintextCost query ≤ maximum

/-- The same submitted plaintext before private known-history indexing. -/
def knownPlaintextCost : Known.Spec.Domain → Nat
  | .inl query => AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost query
  | .inr _ => 0

/-- Directional cells carry no target encryption plaintext. -/
def servicePlaintextCost : ServiceSpec.Domain → Nat
  | .inl _ => 0
  | .inr query => knownPlaintextCost query

private theorem simulate_all_state {ι κ A S : Type} {Spec : OracleSpec ι} {Target : OracleSpec κ}
    (impl : QueryImpl Spec (StateT S (OracleComp Target)))
    (p : Spec.Domain → Prop) (q : Target.Domain → Prop) (work : OracleComp Spec A)
    (bounded : work.AllQueriesSatisfy p)
    (step : ∀ query before, p query → ((impl query).run before).AllQueriesSatisfy q) (before : S) :
    ((simulateQ impl work).run before).AllQueriesSatisfy q := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => trivial
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at bounded
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact allQueriesSatisfy_bind (step query before bounded.1)
      (fun reached => ih reached.1 (bounded.2 reached.1) reached.2)

private theorem simulate_all {ι κ A : Type} {Spec : OracleSpec ι} {Target : OracleSpec κ}
    (impl : QueryImpl Spec (OracleComp Target))
    (p : Spec.Domain → Prop) (q : Target.Domain → Prop) (work : OracleComp Spec A)
    (bounded : work.AllQueriesSatisfy p)
    (step : ∀ query, p query → (impl query).AllQueriesSatisfy q) :
    (simulateQ impl work).AllQueriesSatisfy q := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at bounded
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind (step query bounded.1) (fun reply => ih reply (bounded.2 reply))

/-- Literal indexing preserves every submitted-size fact on the same complete compiler run and arbitrary entering index. -/
theorem compiler_plaintext_fits {A : Type} (maximum : Nat) (work : OracleComp Known.Spec A)
    (bounded : work.AllQueriesSatisfy (fun query => knownPlaintextCost query ≤ maximum)) (next : Nat) :
    ((simulateQ Known.compiler work).run next).AllQueriesSatisfy (PlaintextFits maximum) := by
  apply simulate_all_state Known.compiler _ _ work bounded
  intro query before fits
  rcases query with ((coin | (hash | input)) | raw) | known <;>
    simp_all [Known.compiler, StateT.run, bind_pure_comp, AllQueriesSatisfy,
      isQueryBound_map_iff, isQueryBound_query_iff, PlaintextFits, TargetClass, SourceSeal,
      PlaintextCost, AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost, knownPlaintextCost]

private theorem coins_plaintext_fits {A : Type} (maximum : Nat) (work : ProbComp A) :
    (simulateQ Known.coin work).AllQueriesSatisfy (fun query => knownPlaintextCost query ≤ maximum) := by
  apply simulate_all Known.coin (fun _ => True) _ work (RegistrationNativePlaintextPredicates.queries_true work)
  intro query _fits
  simp [Known.coin, AllQueriesSatisfy, isQueryBound_query_iff,
    knownPlaintextCost, AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost]

/-- Fixed-world cell interpretation adds no plaintext and preserves actual submitted-size facts for all literal CTX queries. -/
theorem evaluate_plaintext_fits {A : Type} (maximum : Nat)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (depth : Nat)
    (work : OracleComp ServiceSpec A)
    (bounded : work.AllQueriesSatisfy (fun query => servicePlaintextCost query ≤ maximum)) :
    (simulateQ (evaluateCells crypto world stop direction depth) work).AllQueriesSatisfy
      (fun query => knownPlaintextCost query ≤ maximum) := by
  apply simulate_all (evaluateCells crypto world stop direction depth) _ _ work bounded
  intro query fits
  cases query with
  | inl cell =>
    change (simulateQ Known.coin
      (implementation crypto world stop direction depth cell)).AllQueriesSatisfy _
    exact coins_plaintext_fits maximum _
  | inr query =>
    change AllQueriesSatisfy (Known.Spec.query query : OracleComp Known.Spec (Known.Spec.Range query))
      (fun query => knownPlaintextCost query ≤ maximum)
    simpa only [AllQueriesSatisfy, isQueryBound_query_iff, servicePlaintextCost] using fits

private theorem plaintext_cost_zero (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain)
    (other : ¬TargetClass SourceSeal query) : PlaintextCost query = 0 := by
  rcases query with ((coin | (hash | input)) | raw) | known <;>
    simp_all [TargetClass, SourceSeal, PlaintextCost, AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost]

/-- Complete submitted-byte allowances add through arbitrary adaptive continuations. -/
theorem plaintext_bind {A B : Type} (first : OracleComp AdaptiveCtxDynamicKnownKeys.Spec A)
    (next : A → OracleComp AdaptiveCtxDynamicKnownKeys.Spec B) (firstBytes nextBytes : Nat)
    (firstBound : PlaintextBound first firstBytes)
    (nextBound : ∀ value, PlaintextBound (next value) nextBytes) :
    PlaintextBound (first >>= next) (firstBytes + nextBytes) := by
  exact isQueryBound_bind Nat.add
    (fun query left right available _allowed => by
      change PlaintextCost query ≤ left + available ∧ PlaintextCost query ≤ available + right
      constructor <;> omega)
    (fun query left right available _allowed => by
      change left + (available - PlaintextCost query) = left + available - PlaintextCost query ∧
        available + right - PlaintextCost query = (available - PlaintextCost query) + right
      constructor <;> omega)
    firstBound nextBound

/-- The cumulative selected plaintext is the number of seal attempts times the public per-seal cap, with every possible reply retained. -/
theorem plaintext_of_seals {A : Type} (work : OracleComp AdaptiveCtxDynamicKnownKeys.Spec A)
    (maximum seals : Nat) (count : work.IsQueryBoundP (TargetClass SourceSeal) seals)
    (fits : work.AllQueriesSatisfy (PlaintextFits maximum)) :
    PlaintextBound work (seals * maximum) := by
  induction work using OracleComp.inductionOn generalizing seals with
  | pure value => trivial
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at count
    rw [allQueriesSatisfy_query_bind_iff] at fits
    by_cases charged : TargetClass SourceSeal query
    · have positive : 0 < seals := count.1.resolve_left (not_not.mpr charged)
      have head : PlaintextBound (AdaptiveCtxDynamicKnownKeys.Spec.query query) maximum := by
        rw [PlaintextBound, isQueryBound_query_iff]
        exact fits.1 charged
      have tail : ∀ reply, PlaintextBound (next reply) ((seals - 1) * maximum) := by
        intro reply
        apply ih reply (seals - 1)
        · simpa only [charged, ite_true] using count.2 reply
        · exact fits.2 reply
      have combined := plaintext_bind _ _ maximum ((seals - 1) * maximum) head tail
      have total : maximum + (seals - 1) * maximum = seals * maximum := by
        calc
          maximum + (seals - 1) * maximum = (1 + (seals - 1)) * maximum := by rw [Nat.add_mul, Nat.one_mul]
          _ = seals * maximum := by congr 1; omega
      simpa only [total] using combined
    · have head : PlaintextBound (AdaptiveCtxDynamicKnownKeys.Spec.query query) 0 := by
        rw [PlaintextBound, isQueryBound_query_iff, plaintext_cost_zero query charged]
      have tail : ∀ reply, PlaintextBound (next reply) (seals * maximum) := by
        intro reply
        apply ih reply seals
        · simpa only [charged, ite_false] using count.2 reply
        · exact fits.2 reply
      simpa only [Nat.zero_add] using plaintext_bind _ _ 0 (seals * maximum) head tail

/-- A literal typed material seal submits its original plaintext at most once, including selected nonce refusal; known material charges zero target plaintext. -/
theorem material_sealing_plaintext (decode : RawDecoder) (material : Slot)
    (context : CtxRecordContext) (plaintext : List UInt8) (next : Nat) :
    PlaintextBound ((simulateQ Known.compiler (Material.sealingCall decode material context plaintext)).run next)
      plaintext.length := by
  cases material <;>
    simp [Material.sealingCall, Known.sealCall, Known.compiler, StateT.run,
      bind_pure_comp, PlaintextBound, isQueryBound_map_iff, isQueryBound_query_iff,
      PlaintextCost, AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost]

/-- Every actual public Slice supplies its original representable length, independently of the adversary or selected material. -/
theorem slice_sealing_plaintext (bounds : PqxdhDeploymentInterface.FreshBounds) (decode : RawDecoder)
    (material : Slot) (context : CtxRecordContext) (plaintext : Slice U8) (next : Nat) :
    PlaintextBound ((simulateQ Known.compiler
      (Material.sealingCall decode material context (TranscriptAuthParts.absSlice plaintext))).run next)
      (RegistrationNativePlaintextPredicates.payloadCap bounds) := by
  have sized : (TranscriptAuthParts.absSlice plaintext).length ≤ RegistrationNativePlaintextPredicates.payloadCap bounds := by
    simp only [TranscriptAuthParts.absSlice, List.length_map]
    exact (Slice.length_ineq plaintext).trans (Nat.le_max_left _ _)
  cases material <;>
    simp [Material.sealingCall, Known.sealCall, Known.compiler, StateT.run,
      bind_pure_comp, PlaintextBound, isQueryBound_map_iff, isQueryBound_query_iff,
      PlaintextCost, AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost, sized]

/-- Raw opening never submits target encryption plaintext, including malformed and admitted selected/known requests. -/
theorem opening_plaintext_zero
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) (next : Nat) :
    PlaintextBound ((simulateQ Known.compiler (Material.openingCall input)).run next) 0 := by
  unfold Material.openingCall
  split
  · trivial
  · split
    · cases input.material <;>
        simp [Known.compiler, StateT.run, bind_pure_comp,
          PlaintextBound, isQueryBound_map_iff, isQueryBound_query_iff,
          PlaintextCost, AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost]
    · trivial

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.PlaintextFits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.PlaintextFits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.plaintext_bind' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.plaintext_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.plaintext_of_seals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.plaintext_of_seals

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.material_sealing_plaintext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.material_sealing_plaintext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.slice_sealing_plaintext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.slice_sealing_plaintext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.opening_plaintext_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.opening_plaintext_zero

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.plaintext_of_seals includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.plaintext_bind,
  OracleComp.isQueryBoundP_query_bind_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.slice_sealing_plaintext includes [
  Aeneas.Std.Slice.length_ineq]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.knownPlaintextCost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.knownPlaintextCost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.servicePlaintextCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.servicePlaintextCost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiler_plaintext_fits' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiler_plaintext_fits
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.evaluate_plaintext_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.evaluate_plaintext_fits

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.evaluate_plaintext_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.queries_true]
