-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCells
import BeaconcryptCore.Computational.RawCtxSelectedParentTable
/-! One private complete76 table is indexed by the exact label and input of initial64, typed ratchet and native ongoing views. Hits reuse the same entire response; misses draw once and preserve every other cell. Source and uniform comparison handlers are kept separate, and the extra76-byte comparison draw is reduction overhead. No source-to-uniform security claim is made here. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable
open PqxdhJointKdf PqxdhJointKdfGame PqxdhFullSecretInputKdf
open RegistrationNativePlatformPublicAdapterArchivalSymmetricCells (Leaf Spec compile)
open RawCtxKdfRequestTable (Table address initialAddress fullResponse initialResponse)
open RawCtxSelectedParentTable (uniformMemo memo_hit memo_miss)
variable {S Value : Type}

private theorem bind_apply {T A B : Type} {m : Type → Type} [Monad m]
    (work : StateT T m A) (next : A → StateT T m B) (before : T) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem pure_apply {T A : Type} {m : Type → Type} [Monad m] (value : A) (before : T) :
    (pure value : StateT T m A) before = pure (value, before) := rfl

noncomputable def handler {J : Type} {oracle : OracleSpec J} (other : QueryImpl oracle (StateT S ProbComp))
    (cell : QueryImpl JointKdfRO (StateT Table ProbComp)) : QueryImpl (oracle + JointKdfRO) (StateT (S × Table) ProbComp)
  | .inl query => fun before => (fun result => (result.1, (result.2, before.2))) <$> (other query).run before.1
  | .inr query => fun before => (fun result => (result.1, (before.1, result.2))) <$> (cell query).run before.2

/-- Any repeated actual cell address returns the same whole76 output and retains its original table. There is only one draw on a miss. -/
theorem memo_repeat (cache : Table) (request : JointKdfAddress) :
    ((do let first ← uniformMemo request
         let second ← uniformMemo request
         pure (first, second)) : StateT Table ProbComp (FullOutput × FullOutput)).run cache =
      (fun result => ((result.1, result.1), result.2)) <$> (uniformMemo request).run cache := by
  cases found : cache request with
  | some output =>
    simp only [StateT.run_bind, memo_hit cache request output found, StateT.run_pure, pure_bind, map_pure]
  | none =>
    simp only [StateT.run_bind]
    rw [memo_miss cache request found]
    simp only [bind_assoc, pure_bind, map_bind]
    apply bind_congr
    intro output
    rw [memo_hit (cache.cacheQuery request output) request output (QueryCache.cacheQuery_self cache request output)]
    rfl

def initialThenNative (input : Std.Array Std.U8 32#usize) :
    OracleComp Leaf (core.option.Option pqxdh.concrete.InitialRatchetKdfResponse × ratchet.RatchetKdfResponse) := do
  let initial ← Leaf.query (.inl (.initialKdf ⟨input, ratchet.INITIAL_RATCHET_INFO⟩))
  let ongoing ← Leaf.query (.inr (.inl ⟨input, ratchet.SYM_RATCHET_INFO⟩))
  pure (initial, ongoing)

private theorem initial_message_ne (input : Std.Array Std.U8 32#usize) :
    initialAddress ⟨input, ratchet.INITIAL_RATCHET_INFO⟩ ≠ address ⟨input, ratchet.SYM_RATCHET_INFO⟩ := by
  simpa only [RawCtxKdfRequestTable.initialAddress, address, PqxdhRefinement.absBytes_INITIAL_RATCHET_INFO,
    PqxdhRefinement.absBytes_SYM_RATCHET_INFO, PqxdhJointKdf.initialAddress, ratchetAddress] using
      PqxdhJointKdf.initialAddress_ne_ratchetAddress (PqxdhRefinement.absBytes input) (PqxdhRefinement.absBytes input)

/-- Initial64 and native ongoing76 use two distinct label addresses, retaining both replies and the complete sequential cache. Output values are not required to differ. -/
theorem initial_native (other : QueryImpl Leaf (StateT S ProbComp)) (before : S) (cache : Table)
    (input : Std.Array Std.U8 32#usize) :
    (simulateQ (handler other uniformMemo) (simulateQ compile (initialThenNative input))).run (before, cache) =
      (do let first ← (uniformMemo (initialAddress ⟨input, ratchet.INITIAL_RATCHET_INFO⟩)).run cache
          let second ← (uniformMemo (address ⟨input, ratchet.SYM_RATCHET_INFO⟩)).run first.2
          pure ((core.option.Option.Some (initialResponse first.1), fullResponse second.1), (before, second.2))) := by
  simp only [initialThenNative, compile, ite_true, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    handler, StateT.run, bind_apply, pure_apply, bind_map_left]

/-- Both cached label addresses retain their own replies and the entire unchanged cache, with no comparison draw. -/
theorem initial_native_hit (other : QueryImpl Leaf (StateT S ProbComp)) (before : S) (cache : Table)
    (input : Std.Array Std.U8 32#usize) (initialOutput messageOutput : FullOutput)
    (initialHit : cache (initialAddress ⟨input, ratchet.INITIAL_RATCHET_INFO⟩) = some initialOutput)
    (messageHit : cache (address ⟨input, ratchet.SYM_RATCHET_INFO⟩) = some messageOutput) :
    (simulateQ (handler other uniformMemo) (simulateQ compile (initialThenNative input))).run (before, cache) =
      pure ((core.option.Option.Some (initialResponse initialOutput), fullResponse messageOutput), (before, cache)) := by
  simp only [initial_native, memo_hit cache _ initialOutput initialHit, pure_bind,
    memo_hit cache _ messageOutput messageHit]

private theorem message_lookup (cache : Table) (input : Std.Array Std.U8 32#usize) (output : FullOutput) :
    (cache.cacheQuery (initialAddress ⟨input, ratchet.INITIAL_RATCHET_INFO⟩) output)
      (address ⟨input, ratchet.SYM_RATCHET_INFO⟩) = cache (address ⟨input, ratchet.SYM_RATCHET_INFO⟩) :=
  QueryCache.cacheQuery_of_ne cache output (initial_message_ne input).symm

/-- Two fresh label addresses sample two complete76 cells in source order and retain both bindings. No output-inequality condition is used. -/
theorem initial_native_miss (other : QueryImpl Leaf (StateT S ProbComp)) (before : S) (cache : Table)
    (input : Std.Array Std.U8 32#usize)
    (initialMiss : cache (initialAddress ⟨input, ratchet.INITIAL_RATCHET_INFO⟩) = none)
    (messageMiss : cache (address ⟨input, ratchet.SYM_RATCHET_INFO⟩) = none) :
    (simulateQ (handler other uniformMemo) (simulateQ compile (initialThenNative input))).run (before, cache) =
      (do let initialOutput ← $ᵗ FullOutput
          let messageOutput ← $ᵗ FullOutput
          pure ((core.option.Option.Some (initialResponse initialOutput), fullResponse messageOutput),
            (before, (cache.cacheQuery (initialAddress ⟨input, ratchet.INITIAL_RATCHET_INFO⟩) initialOutput).cacheQuery (address ⟨input, ratchet.SYM_RATCHET_INFO⟩) messageOutput))) := by
  simp only [initial_native, memo_miss cache _ initialMiss, bind_assoc, pure_bind,
    fun output => memo_miss _ _ ((message_lookup cache input output).trans messageMiss)]

/-- The two-label comparison uses at most two complete76 miss draws; this152-byte comparison cost never changes original source counters. -/
theorem initial_native_uniform_bound (other : QueryImpl Leaf (StateT S ProbComp)) (before : S) (cache : Table)
    (input : Std.Array Std.U8 32#usize) :
    ((simulateQ (handler other uniformMemo) (simulateQ compile (initialThenNative input))).run (before, cache)).IsTotalQueryBound 152 := by
  simpa only [initial_native] using
    (OracleComp.isTotalQueryBound_bind
      (RawCtxSelectedParentTable.memo_uniform_bound cache (initialAddress ⟨input, ratchet.INITIAL_RATCHET_INFO⟩))
      (fun first => OracleComp.isTotalQueryBound_bind
        (RawCtxSelectedParentTable.memo_uniform_bound first.2 (address ⟨input, ratchet.SYM_RATCHET_INFO⟩))
        (fun second => show (pure ((core.option.Option.Some (initialResponse first.1), fullResponse second.1),
          (before, second.2)) : ProbComp _).IsTotalQueryBound 0 from trivial)))

/-- Two hits consume no comparison randomness, even if their stored output values happen to be equal. -/
theorem initial_native_hit_uniform_bound (other : QueryImpl Leaf (StateT S ProbComp)) (before : S) (cache : Table)
    (input : Std.Array Std.U8 32#usize) (initialOutput messageOutput : FullOutput)
    (initialHit : cache (initialAddress ⟨input, ratchet.INITIAL_RATCHET_INFO⟩) = some initialOutput)
    (messageHit : cache (address ⟨input, ratchet.SYM_RATCHET_INFO⟩) = some messageOutput) :
    ((simulateQ (handler other uniformMemo) (simulateQ compile (initialThenNative input))).run (before, cache)).IsTotalQueryBound 0 := by
  simpa only [initial_native_hit other before cache input initialOutput messageOutput initialHit messageHit] using
    (show (pure ((core.option.Option.Some (initialResponse initialOutput), fullResponse messageOutput),
      (before, cache)) : ProbComp _).IsTotalQueryBound 0 from trivial)

/-- A cached initial cell leaves at most the message cell's76 comparison samples. -/
theorem initial_native_initial_hit_uniform_bound (other : QueryImpl Leaf (StateT S ProbComp)) (before : S) (cache : Table)
    (input : Std.Array Std.U8 32#usize) (initialOutput : FullOutput)
    (initialHit : cache (initialAddress ⟨input, ratchet.INITIAL_RATCHET_INFO⟩) = some initialOutput) :
    ((simulateQ (handler other uniformMemo) (simulateQ compile (initialThenNative input))).run (before, cache)).IsTotalQueryBound 76 := by
  simpa only [initial_native, memo_hit cache _ initialOutput initialHit, pure_bind] using
    (OracleComp.isTotalQueryBound_bind
      (RawCtxSelectedParentTable.memo_uniform_bound cache (address ⟨input, ratchet.SYM_RATCHET_INFO⟩))
      (fun second => show (pure ((core.option.Option.Some (initialResponse initialOutput), fullResponse second.1),
        (before, second.2)) : ProbComp _).IsTotalQueryBound 0 from trivial))

/-- A cached message cell survives either an initial hit or a fresh initial-cell insertion. -/
theorem initial_native_message_hit (other : QueryImpl Leaf (StateT S ProbComp)) (before : S) (cache : Table)
    (input : Std.Array Std.U8 32#usize) (messageOutput : FullOutput)
    (messageHit : cache (address ⟨input, ratchet.SYM_RATCHET_INFO⟩) = some messageOutput) :
    (simulateQ (handler other uniformMemo) (simulateQ compile (initialThenNative input))).run (before, cache) =
      (do let first ← (uniformMemo (initialAddress ⟨input, ratchet.INITIAL_RATCHET_INFO⟩)).run cache
          pure ((core.option.Option.Some (initialResponse first.1), fullResponse messageOutput), (before, first.2))) := by
  cases found : cache (initialAddress ⟨input, ratchet.INITIAL_RATCHET_INFO⟩) with
  | none =>
      simp only [initial_native, memo_miss cache _ found, bind_assoc, pure_bind,
        fun output => memo_hit _ _ messageOutput ((message_lookup cache input output).trans messageHit)]
  | some output => simp only [initial_native, memo_hit cache _ output found, pure_bind, memo_hit cache _ messageOutput messageHit]

/-- A cached message cell leaves at most the initial cell's76 comparison samples. -/
theorem initial_native_message_hit_uniform_bound (other : QueryImpl Leaf (StateT S ProbComp)) (before : S) (cache : Table)
    (input : Std.Array Std.U8 32#usize) (messageOutput : FullOutput)
    (messageHit : cache (address ⟨input, ratchet.SYM_RATCHET_INFO⟩) = some messageOutput) :
    ((simulateQ (handler other uniformMemo) (simulateQ compile (initialThenNative input))).run (before, cache)).IsTotalQueryBound 76 := by
  simpa only [initial_native_message_hit other before cache input messageOutput messageHit] using
    (OracleComp.isTotalQueryBound_bind
      (RawCtxSelectedParentTable.memo_uniform_bound cache (initialAddress ⟨input, ratchet.INITIAL_RATCHET_INFO⟩))
      (fun first => show (pure ((core.option.Option.Some (initialResponse first.1), fullResponse messageOutput),
        (before, first.2)) : ProbComp _).IsTotalQueryBound 0 from trivial))

/-- The generic shared-table handler specializes exactly to the actual fixed-source memoization handler, retaining arbitrary external state and all original leaf effects. -/
theorem handler_source (source : FixedHkdfSha512NoSaltSource) (other : QueryImpl Leaf (StateT S ProbComp)) :
    handler other (RawCtxKdfRequestTable.memoImpl source) = RawCtxKdfRequestTable.tableImpl source other := by
  funext query before
  cases query <;> simp only [handler, RawCtxKdfRequestTable.tableImpl, StateT.run, bind_pure_comp]

/-- The whole actual initial-record/native source program has one shared complete76 memo table under this same generic interpreter, from actual empty-table initialization. -/
theorem source_cold {Auxiliary : Type} (source : FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (work : OracleComp Leaf Value) (before : RawCtxSharedPrimitive.SharedState Auxiliary) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalSymmetricCells.leaf source writer) work).run before =
      (fun result => (result.1, result.2.1)) <$>
        (simulateQ (handler (RegistrationNativePlatformPublicAdapterArchivalSymmetricCells.leaf source writer)
          (RawCtxKdfRequestTable.memoImpl source)) (simulateQ compile work)).run (before, ∅) := by
  rw [handler_source]
  exact RegistrationNativePlatformPublicAdapterArchivalSymmetricCells.cold_table source writer work before

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.memo_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.memo_repeat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.initial_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.initial_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.source_cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.source_cold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.initial_native_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.initial_native_hit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.initial_native_miss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.initial_native_miss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.initial_native_uniform_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.initial_native_uniform_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.initial_native_hit_uniform_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.initial_native_hit_uniform_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.initial_native_initial_hit_uniform_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.initial_native_initial_hit_uniform_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.initial_native_message_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.initial_native_message_hit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.initial_native_message_hit_uniform_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.initial_native_message_hit_uniform_bound

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable
