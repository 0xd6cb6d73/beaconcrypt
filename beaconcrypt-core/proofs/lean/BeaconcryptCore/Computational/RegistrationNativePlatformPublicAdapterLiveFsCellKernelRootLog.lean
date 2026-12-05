-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount
import BeaconcryptCore.Computational.PqxdhCorrelatedExpandHybrid
/-! Private chronological root-family logging forwards the exact original reply and charges only actual family queries. -/
open CoreModels OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog
open PqxdhCorrelatedExtractFamily (Message)
open PqxdhCorrelatedExpand (RootSpec)

/-- The observer records labels only in private state and forwards every original root or coin query exactly once. -/
def handler : QueryImpl RootSpec (StateT (List Message) (OracleComp RootSpec)) := fun query past => do
  let reply ← RootSpec.query query
  pure (reply, match query with | .inl _ => past | .inr label => past ++ [label])

/-- Discarding the label log recovers the literal original root query. -/
theorem query_forget (query : RootSpec.Domain) (past : List Message) :
    Prod.fst <$> (handler query).run past = RootSpec.query query := by
  cases query <;> simp [handler, StateT.run, bind_pure_comp]

/-- The private observer leaves an arbitrary adaptive root client and all ordinary queries unchanged. -/
theorem program_forget {Value : Type} (work : OracleComp RootSpec Value) (past : List Message) :
    Prod.fst <$> (simulateQ handler work).run past = work := by
  induction work using OracleComp.inductionOn generalizing past with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    calc
      (do let result ← (handler query).run past
          Prod.fst <$> (simulateQ handler (next result.1)).run result.2) =
          (Prod.fst <$> (handler query).run past) >>= fun reply => next reply := by
        simp only [bind_map_left]
        exact bind_congr (fun result => ih result.1 result.2)
      _ = _ := by rw [query_forget]

def cost : RootSpec.Domain → Nat
  | .inl _ => 0
  | .inr _ => 1

/-- The actual root-query budget bounds every supported private label history, including repeats. -/
theorem program_bound {Value : Type} (work : OracleComp RootSpec Value) (cap : Nat)
    (bounded : work.IsQueryBoundP PqxdhCorrelatedExpandHybrid.IsRoot cap) (past : List Message)
    (result : Value × List Message) (supported : result ∈ support ((simulateQ handler work).run past)) :
    result.2.length ≤ past.length + cap := by
  have bound0 : result.2.length ≤ past.length + (0 + cap) := by
    apply RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.counted handler cost
      (fun query => by cases query <;> simp [cost])
      (fun k labels => labels.length ≤ past.length + k)
      (by intro k d labels h; omega) ?_ work cap ?_ 0 past (by simp) result supported
    · intro query k labels prior actual reached
      cases query with
      | inl coin =>
        simp only [handler, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at reached
        obtain ⟨reply, _, same⟩ := reached
        cases same
        simpa [cost] using prior
      | inr label =>
        simp only [handler, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at reached
        obtain ⟨reply, _, same⟩ := reached
        cases same
        simp only [cost, List.length_append, List.length_singleton]
        omega
    · apply IsQueryBoundP.of_imp _ bounded
      intro query counted
      cases query <;> simp_all [cost, PqxdhCorrelatedExpandHybrid.IsRoot]
  simpa only [Nat.zero_add] using bound0

#guard_full_output_values program_forget includes [query_forget]
#guard_full_output_values program_bound includes [RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.counted]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.handler' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.query_forget' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.query_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.program_forget' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.program_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.cost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.program_bound
