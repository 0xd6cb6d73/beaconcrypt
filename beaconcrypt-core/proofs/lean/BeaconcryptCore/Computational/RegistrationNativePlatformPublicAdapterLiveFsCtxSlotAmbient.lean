-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotKnown

/-! Original probabilistic allocation, writers and surrounding work retain their literal coins while the compiler preserves its entire selected and known CTX state. No history entry is allocated for an ordinary coin draw. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known
open CtxRomAuth AdaptiveCtxReceive

private theorem state_map_apply {A B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

private theorem state_lift_apply {A S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (before : S) :
    (monadLift work : StateT S m A) before = (fun value => (value, before)) <$> work := by
  change (work >>= fun value => pure (value, before)) = _
  rw [bind_pure_comp]

/-- A literal uniform query uses only the selected interface's original ambient coin branch. -/
def coin : QueryImpl unifSpec (OracleComp Spec) :=
  fun query => Spec.query (.inl (.inl (.inl query)))

/-- A forwarded draw preserves the next index, selected entry, every known entry and authoritative cache. -/
theorem coin_query_source (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : unifSpec.Domain) (before : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (source real decode crypto key) (coin query)).run before =
      (fun value => (value, before)) <$> (unifSpec.query query : ProbComp _) := by
  rcases before with ⟨next, state⟩
  rw [coin, simulateQ_spec_query, selected_run]
  simp only [AdaptiveCtxDynamicKnownKeys.sourceImpl, AdaptiveCtxSharedModes.localImpl,
    AdaptiveCtxSharedHash.localImpl, AdaptiveCtxSharedHash.hashImpl, StateT.run]
  cases real
  all_goals simp only [AdaptiveCtxSharedReplay.localImpl, Bool.false_eq_true, ite_false, ite_true,
    simulateQ_bind, simulateQ_pure, simulateQ_query]
  all_goals simp [OracleSpec.query, state_map_apply, state_lift_apply, Functor.map_map]

/-- Complete adaptive probabilistic source work retains its actual result and the entire unchanged CTX compiler state. -/
theorem coin_program_source (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    {A : Type} (work : ProbComp A) (before : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (source real decode crypto key) (simulateQ coin work)).run before =
      (fun value => (value, before)) <$> work := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query continuation ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, coin_query_source,
        bind_map_left, map_bind, ih]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin_query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin_program_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin_program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin_query_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.Untouched,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.compiler,
  BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys.sourceImpl]
