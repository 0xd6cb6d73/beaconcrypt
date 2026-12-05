-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys
import BeaconcryptCore.Computational.FullOutputValidationValueGuards

/-! Known-material requests use literal known-key calls with an internal monotone history index. Every request retains the complete target source state and shared cache. Untouched histories start empty and are derived from initialization and exact one-index updates, independently of key-byte aliases. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
namespace Known
open CtxRomAuth AdaptiveCtxReceive

/-- A known request carries its actual known key and decoder; the interpreter allocates its private history index. -/
structure Input where
  key : CtxKey
  decode : RawDecoder
  request : ReceiveSpec.Domain

/-- Reply types are the original CTX reply types. -/
abbrev KnownSpec : OracleSpec Input := fun input => ReceiveSpec.Range input.request

/-- A local source interface before the internal history index is assigned. -/
abbrev Spec := ReceiveSpec + KnownSpec

/-- Literal selected calls retain the counter; every known call receives the next unused index. -/
def compiler : QueryImpl Spec (StateT Nat (OracleComp AdaptiveCtxDynamicKnownKeys.Spec)) :=
  fun query next => match query with
  | .inl selected => do
      let answer ← AdaptiveCtxDynamicKnownKeys.Spec.query (.inl selected)
      pure (answer, next)
  | .inr known => do
      let answer ← AdaptiveCtxDynamicKnownKeys.Spec.query
        (.inr ⟨next, known.key, known.decode, known.request⟩)
      pure (answer, next + 1)

/-- The original one-key source interprets the exact compiled request and full counter/source tuple. -/
noncomputable def source (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    QueryImpl Spec (StateT (Nat × AdaptiveCtxDynamicKnownKeys.SourceState) ProbComp) :=
  ((AdaptiveCtxDynamicKnownKeys.sourceImpl real decode crypto key).mapStateTBase compiler).flattenStateT

/-- All history indices at or above the counter remain untouched. -/
def Untouched (state : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) : Prop :=
  ∀ index, state.1 ≤ index → state.2.others index = AdaptiveCtxSharedModes.initialEntry

/-- All histories beyond the initial counter are the actual initial entries. -/
theorem initial_untouched : Untouched (0, AdaptiveCtxDynamicKnownKeys.initialSource) := by
  intro index below
  rfl

/-- The full compiled selected step keeps the original target reply/source state and the same counter. -/
theorem selected_run (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : ReceiveSpec.Domain) (next : Nat) (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (source real decode crypto key (.inl query)).run (next, state) =
      (fun result => (result.1, (next, result.2))) <$>
        (AdaptiveCtxDynamicKnownKeys.sourceImpl real decode crypto key (.inl query)).run state := by
  change (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl real decode crypto key)
      (do let answer ← AdaptiveCtxDynamicKnownKeys.Spec.query (.inl query)
          pure (answer, next))).run state = _
  simp
/-- Each actual known call retains the full target source state and advances only the allocation counter. -/
theorem known_run (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (known : Input) (next : Nat) (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (source real decode crypto key (.inr known)).run (next, state) =
      (fun result => (result.1, (next + 1, result.2))) <$>
        (AdaptiveCtxDynamicKnownKeys.sourceImpl real decode crypto key
          (.inr ⟨next, known.key, known.decode, known.request⟩)).run state := by
  change (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl real decode crypto key)
      (do let answer ← AdaptiveCtxDynamicKnownKeys.Spec.query
            (.inr ⟨next, known.key, known.decode, known.request⟩)
          pure (answer, next + 1))).run state = _
  simp

/-- Every supported completed request preserves untouched future histories from the actual source updates. -/
theorem source_preserves (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : Spec.Domain) (before : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (untouched : Untouched before) :
    ∀ result ∈ support ((source real decode crypto key query).run before), Untouched result.2 := by
  rcases before with ⟨next, state⟩
  cases query <;> intro result supported
  all_goals simp only [selected_run, known_run, support_map] at supported
  all_goals obtain ⟨inner, supported, rfl⟩ := supported
  all_goals unfold AdaptiveCtxDynamicKnownKeys.sourceImpl at supported
  all_goals simp only [StateT.run, bind_pure_comp, support_map] at supported
  all_goals obtain ⟨localResult, supported, rfl⟩ := supported
  all_goals intro index above
  all_goals dsimp only at above ⊢
  all_goals first
    | exact untouched index above
    | simpa only [Function.update_of_ne (show index ≠ next by omega)] using
        untouched index (show next ≤ index by omega)

/-- Every adaptive compiled program derives its untouched-history property from the actual initial source. -/
theorem program_untouched (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    {Result : Type} (work : OracleComp Spec Result) :
    ∀ result ∈ support ((simulateQ (source real decode crypto key) work).run
      (0, AdaptiveCtxDynamicKnownKeys.initialSource)), Untouched result.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query (source real decode crypto key) Untouched
    (source_preserves real decode crypto key) work (0, AdaptiveCtxDynamicKnownKeys.initialSource) initial_untouched

/-- The next known command's entire actual history is initial on every reached program outcome. -/
theorem next_entry (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    {Result : Type} (work : OracleComp Spec Result)
    (result : Result × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (source real decode crypto key) work).run
      (0, AdaptiveCtxDynamicKnownKeys.initialSource))) :
    result.2.2.others result.2.1 = AdaptiveCtxSharedModes.initialEntry :=
  program_untouched real decode crypto key work result supported result.2.1 (Nat.le_refl _)

end Known
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.Input' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.Input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.KnownSpec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.KnownSpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.Spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.Spec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.compiler' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.compiler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.Untouched' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.Untouched

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.initial_untouched' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.initial_untouched

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.selected_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.selected_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.known_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.known_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source_preserves

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.program_untouched' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.program_untouched

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.next_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.next_entry

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.compiler excludes [
  BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys.sourceImpl,
  BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys.initialSource,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.Untouched]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.program_untouched includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source_preserves,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.initial_untouched,
  OracleComp.simulateQ_run_preserves_inv_of_query]
