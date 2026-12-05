-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialSeal

/-! Original allocator and writer coins cross the actual first-record dispatcher without changing any reached-Word coordinate or its temporary query Boolean. Their full result remains coupled to the original probabilistic work; no World counter or CTX history is charged by forwarding a platform coin. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Each actual platform coin is forwarded literally with no seal accounting or reached-bit update. -/
theorem coin_query (material : Slot) (context : CtxRecordContext) (query : unifSpec.Domain) :
    simulateQ (queries (n := n) (source := source) (P := P) (KemSK := KemSK) material context) (Known.coin query) =
      StateT.lift (StateT.lift (ctxQueries (.inl (.inl (.inl query)))) : ServiceM n source P KemSK _) := by
  simp only [Known.coin, simulateQ_spec_query, queries]

private theorem double_lift_run {A : Type} (work : OracleComp ServiceSpec A) (seen : Bool)
    (before : State n source P KemSK) :
    (((StateT.lift (StateT.lift work : ServiceM n source P KemSK A) :
      QueryM (n := n) (source := source) (P := P) (KemSK := KemSK) A).run seen).run before) =
      (fun value => ((value, seen), before)) <$> work := by
  simp only [StateT.run_lift, StateT.run_map, bind_pure_comp, Functor.map_map]

private theorem coin_bind_run {A B : Type}
    (work : QueryM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (next : A → QueryM (n := n) (source := source) (P := P) (KemSK := KemSK) B)
    (seen : Bool) (before : State n source P KemSK) :
    (((work >>= next).run seen).run before) = (do
      let result ← (work.run seen).run before
      ((next result.1.1).run result.1.2).run result.2) := by
  simp only [StateT.run_bind]

/-- Every adaptive original platform coin program retains its full result and exact complete Word/Boolean state. -/
theorem coin_word_run {A : Type} (material : Slot) (context : CtxRecordContext)
    (work : ProbComp A) (seen : Bool) (before : State n source P KemSK) :
    (((simulateQ (queries material context) (simulateQ Known.coin work)).run seen).run before) =
      (fun value => ((value, seen), before)) <$> simulateQ ctxQueries (simulateQ Known.coin work) := by
  induction work using OracleComp.inductionOn generalizing seen before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query continuation ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, coin_query, coin_bind_run, double_lift_run]
      simp only [bind_map_left, ih, map_bind]
      simp only [Known.coin, simulateQ_spec_query]


/-- In either CTX mode, the original ambient program retains its exact result and every Word, Boolean and CTX compiler coordinate. -/
theorem coin_word_source {A : Type} (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (material : Slot) (context : CtxRecordContext) (work : ProbComp A)
    (seen : Bool) (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Known.source real decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((simulateQ (queries material context) (simulateQ Known.coin work)).run seen).run before))).run ctx =
      (fun value => (((value, seen), before), ctx)) <$> work := by
  rw [coin_word_run]
  simp only [simulateQ_map, evaluate_ctx]
  rw [StateT.run_map, Known.coin_program_source]
  simp only [Functor.map_map]

/-- Supported actual allocator/writer coin work derives its full post-prefix without a body or postcondition premise. -/
theorem coin_word_prefix {A : Type} (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (material : Slot) (context : CtxRecordContext) (work : ProbComp A)
    (seen : Bool) (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((A × Bool) × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source real decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((simulateQ (queries material context) (simulateQ Known.coin work)).run seen).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [coin_word_source, support_map] at supported
  obtain ⟨value, _reached, rfl⟩ := supported
  exact held

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_word_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_word_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_word_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_word_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_word_run includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_query]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_word_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin_program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_word_prefix includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_word_source]
