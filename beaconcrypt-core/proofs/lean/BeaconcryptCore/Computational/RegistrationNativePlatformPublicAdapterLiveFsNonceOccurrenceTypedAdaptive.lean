-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceTypedAllowance

/-! Arbitrary adaptive typed programs share one total entering physical/lifetime allowance. The stronger internal continuation rule keeps the same supported full result, reached invariant and remaining potential, so later low/Word composition cannot reset a per-call budget. Its terminal pure instance yields the whole typed-program selected sealing cap. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I A B : Type} {base : OracleSpec I}
variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (exposed : Bool) (world : CellService.World) (stop : Direction → Nat)
variable (direction : Direction) (ordinal : Nat)

/-- The actual typed program and actual continuation share one total entering allowance; continuation obligations stay local to internal composition. -/
theorem compiled_typed_continuation_bound (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (next : ((A × (List (Option CellService.Handle) × State n source P KemSK)) × Nat) →
      OracleComp AdaptiveCtxDynamicKnownKeys.Spec B)
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat)
    (held : LifetimeInvariant rootIndex before.2)
    (later : ∀ actual, actual ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        ((simulateQ (Component.Commands.typedQueries cfg rootIndex exposed) work).run before))).run counter) →
      LifetimeInvariant rootIndex actual.1.2.2 → (next actual).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (lifetimeAllowance direction ordinal cfg.selected actual.1.2.2)) :
    (((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((simulateQ (Component.Commands.typedQueries cfg rootIndex exposed) work).run before))).run counter) >>= next).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (lifetimeAllowance direction ordinal cfg.selected before.2) := by
  induction work using OracleComp.inductionOn generalizing before counter with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind] at *
    exact later ((value, before), counter) (by simp only [support_pure, Set.mem_singleton_iff]) held
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    have within := typed_lifetime_charge_le direction ordinal rootIndex cfg.selected query before.2 held
    have bounded := compiled_typed_lifetime_charge_bound direction ordinal cfg rootIndex exposed world stop query before counter
    have composed := isQueryBoundP_bind bounded (m := lifetimeAllowance direction ordinal cfg.selected before.2 -
      typedLifetimeCharge direction ordinal query before.2) (fun actual queried => by
        have paid := compiled_typed_lifetime_payment direction ordinal cfg rootIndex exposed world stop query before counter held actual queried
        have middleHeld := compiled_typed_lifetime_invariant direction ordinal cfg rootIndex exposed world stop query before counter held actual queried
        have tail := ih actual.1.1 actual.1.2 actual.2 middleHeld (fun result continued finalHeld => by
          apply later result ?_ finalHeld
          simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
          exact (mem_support_bind_iff _ _ _).mpr ⟨actual, queried, continued⟩)
        exact tail.mono (by omega))
    simpa only [Nat.add_sub_of_le within] using composed

/-- All adaptive original typed commands together spend at most the SAME entering shared allowance, regardless of command count or replies. -/
theorem compiled_typed_program_lifetime_bound (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat)
    (held : LifetimeInvariant rootIndex before.2) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((simulateQ (Component.Commands.typedQueries cfg rootIndex exposed) work).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (lifetimeAllowance direction ordinal cfg.selected before.2) := by
  have bounded := compiled_typed_continuation_bound cfg rootIndex exposed world stop direction ordinal work pure before counter held
    (fun _ _ _ => isQueryBoundP_pure _ _ _)
  simpa only [bind_pure] using bounded

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_continuation_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_continuation_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_continuation_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_lifetime_charge_le, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_lifetime_charge_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_lifetime_payment, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_lifetime_invariant]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_program_lifetime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_program_lifetime_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_program_lifetime_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_continuation_bound]
