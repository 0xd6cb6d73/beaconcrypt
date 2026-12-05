-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.AdaptiveCtxPlaintextQueryBounds
import BeaconcryptCore.Computational.PqxdhRecordLiftCtxProgramBounds

/-! Syntactic byte budgets from reached request sizes and actual sealing counts. The certificate covers every adaptive reply; it is separate from deterministic runtime cost. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.AdaptiveCtxFullOutputPlaintextBudgets
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_mono weighted_indicator)
open AdaptiveCtxPlaintextQueryBounds (SourcePlaintextCost SourcePlaintextBound)
open AdaptiveCtxQueryBounds (SourceSeal)

theorem weighted_of_sizes {I Result : Type} {spec : OracleSpec I}
    (cost larger : spec.Domain → Nat) (client : OracleComp spec Result)
    (sizes : client.AllQueriesSatisfy (fun query => cost query ≤ larger query))
    (bound : Nat) (bounded : Weighted larger client bound) : Weighted cost client bound := by
  induction client using OracleComp.inductionOn generalizing bound
  case query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at sizes
    rw [Weighted, isQueryBound_query_bind_iff] at bounded ⊢
    refine ⟨sizes.1.trans bounded.1, fun reply => ?_⟩
    exact weighted_mono cost (next reply) _ _ (ih reply (sizes.2 reply) _ (bounded.2 reply)) (by omega)
  case pure value => trivial

theorem source_plaintext_bound_of_sizes {Result : Type}
    (client : OracleComp AdaptiveCtxReceive.ReceiveSpec Result) (cap qSeal : Nat)
    (sizes : client.AllQueriesSatisfy (fun query => SourcePlaintextCost query ≤ cap))
    (seals : client.IsQueryBoundP SourceSeal qSeal) :
    SourcePlaintextBound client (qSeal * cap) := by
  have normalized : ∀ query, SourcePlaintextCost query ≤ cap →
      SourcePlaintextCost query ≤ (if SourceSeal query then cap else 0) := by
    rintro ((coin | (hash | input)) | raw) bounded <;>
      simp_all [SourcePlaintextCost, SourceSeal]
  have reached := sizes.mono normalized
  have counted := weighted_indicator SourceSeal cap client qSeal seals
  simpa only [SourcePlaintextBound, Weighted, Nat.mul_comm] using
    weighted_of_sizes SourcePlaintextCost (fun query => if SourceSeal query then cap else 0)
      client reached (cap * qSeal) counted

end BeaconcryptCore.Computational.AdaptiveCtxFullOutputPlaintextBudgets

/-- info: 'BeaconcryptCore.Computational.AdaptiveCtxFullOutputPlaintextBudgets.weighted_of_sizes' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.AdaptiveCtxFullOutputPlaintextBudgets.weighted_of_sizes
/-- info: 'BeaconcryptCore.Computational.AdaptiveCtxFullOutputPlaintextBudgets.source_plaintext_bound_of_sizes' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.AdaptiveCtxFullOutputPlaintextBudgets.source_plaintext_bound_of_sizes
