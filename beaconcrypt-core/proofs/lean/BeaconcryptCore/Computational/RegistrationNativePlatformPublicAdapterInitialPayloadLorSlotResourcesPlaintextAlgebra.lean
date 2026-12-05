-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase
/-! Cumulative submitted plaintext follows from the actual selected-seal count and per-submission source Slice cap. The accounting includes every adaptive reply and nonce-rejected repeat. -/
open CoreModels OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextAlgebra
open AdaptiveCtxDynamicKnownKeys AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase (Sized)
private theorem unsealed_zero (query : Spec.Domain)
    (unsealed : ¬ TargetClass AdaptiveCtxQueryBounds.SourceSeal query) : PlaintextCost query = 0 := by
  rcases query with ((coin | (hash | input)) | raw) | known <;>
    simp_all [TargetClass, AdaptiveCtxQueryBounds.SourceSeal, PlaintextCost, AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost]

private theorem weighted_aux {X : Type} (work : OracleComp Spec X) (maximum count available : Nat)
    (room : count * maximum ≤ available)
    (seals : work.IsQueryBoundP (TargetClass AdaptiveCtxQueryBounds.SourceSeal) count)
    (sized : work.AllQueriesSatisfy (Sized maximum)) : PlaintextBound work available := by
  induction work using OracleComp.inductionOn generalizing count available with
  | pure value => trivial
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at seals
    rw [allQueriesSatisfy_query_bind_iff] at sized
    rw [PlaintextBound, isQueryBound_query_bind_iff]
    by_cases sealed : TargetClass AdaptiveCtxQueryBounds.SourceSeal query
    · have positive : 0 < count := seals.1.resolve_left (not_not.mpr sealed)
      have cap : PlaintextCost query ≤ maximum := sized.1
      have residual : (count - 1) * maximum ≤ available - PlaintextCost query := by
        obtain ⟨prior, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
        simp only [Nat.succ_sub_one, Nat.succ_mul] at room ⊢
        omega
      constructor
      · have enough : maximum ≤ count * maximum := by
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right maximum positive
        exact cap.trans (enough.trans room)
      · intro reply
        exact ih reply (count - 1) _ residual (by simpa only [sealed, ite_true] using seals.2 reply) (sized.2 reply)
    · have zero := unsealed_zero query sealed
      constructor
      · omega
      · intro reply
        simpa only [PlaintextBound, zero, Nat.sub_zero] using
          ih reply count available room (by simpa only [sealed, ite_false] using seals.2 reply) (sized.2 reply)

/-- The source count and actual per-submission cap yield the finite cumulative byte bill. -/
theorem weighted_bound {X : Type} (work : OracleComp Spec X) (maximum count : Nat)
    (seals : work.IsQueryBoundP (TargetClass AdaptiveCtxQueryBounds.SourceSeal) count)
    (sized : work.AllQueriesSatisfy (Sized maximum)) : PlaintextBound work (count * maximum) :=
  weighted_aux work maximum count (count * maximum) (Nat.le_refl _) seals sized
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextAlgebra

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextAlgebra.weighted_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextAlgebra.weighted_bound
