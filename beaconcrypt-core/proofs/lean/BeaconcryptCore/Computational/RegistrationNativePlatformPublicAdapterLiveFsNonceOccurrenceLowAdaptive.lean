-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceTypedAdaptive

/-! The actual fixed raw compiler enters its original typed AST once, with its actual exposure bit and local observation reset. Exact result reassociation transports the internal continuation budget without resetting allowance or changing the reached Word. The terminal pure continuation gives the raw-call cap; later Word/controller composition supplies the invariant internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I B : Type} {base : OracleSpec I}
private theorem low_counter_map_apply {X Y S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = (fun actual => (f actual.1, actual.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- The literal raw low call and SAME actual continuation share one total entering allowance, retaining the reached invariant and ordered observations. -/
theorem compiled_low_continuation_bound (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (next : (((RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option CellService.Handle)) ×
      State n source P KemSK) × Nat) → OracleComp AdaptiveCtxDynamicKnownKeys.Spec B)
    (before : State n source P KemSK) (counter : Nat) (held : LifetimeInvariant rootIndex before)
    (later : ∀ actual, actual ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        ((Component.Commands.lowQueries cfg rootIndex parsed query).run before))).run counter) →
      LifetimeInvariant rootIndex actual.1.2 → (next actual).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (lifetimeAllowance direction ordinal cfg.selected actual.1.2)) :
    (((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.lowQueries cfg rootIndex parsed query).run before))).run counter) >>= next).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (lifetimeAllowance direction ordinal cfg.selected before) := by
  let exposed := RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
    (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, query)))
  let work := simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
    (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query)
  let join : ((RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK)) × Nat) →
      (((RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option CellService.Handle)) × State n source P KemSK) × Nat) :=
    fun actual => (((actual.1.1, actual.1.2.1), actual.1.2.2), actual.2)
  have run : ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.lowQueries cfg rootIndex parsed query).run before))).run counter) =
      join <$> ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        ((simulateQ (Component.Commands.typedQueries cfg rootIndex exposed) work).run ([], before)))).run counter) := by
    simp only [Component.Commands.lowQueries, StateT.run, simulateQ_map, low_counter_map_apply]
    rfl
  rw [run] at later ⊢
  rw [bind_map_left]
  apply compiled_typed_continuation_bound cfg rootIndex exposed world stop direction ordinal work (fun actual => next (join actual))
    ([], before) counter held
  intro actual supported finalHeld
  apply later (join actual) ?_ finalHeld
  rw [support_map]
  exact ⟨actual, supported, rfl⟩

/-- The complete actual raw low call uses at most its entering shared allowance, including original malformed/refusal branches. -/
theorem compiled_low_lifetime_bound (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n source P KemSK) (counter : Nat) (held : LifetimeInvariant rootIndex before) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.lowQueries cfg rootIndex parsed query).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (lifetimeAllowance direction ordinal cfg.selected before) := by
  have bounded := compiled_low_continuation_bound cfg rootIndex world stop direction ordinal parsed query pure before counter held
    (fun _ _ _ => isQueryBoundP_pure _ _ _)
  simpa only [bind_pure] using bounded

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_low_continuation_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_low_continuation_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_low_continuation_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_continuation_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.lowQueries]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_low_lifetime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_low_lifetime_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_low_lifetime_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_low_continuation_bound]
