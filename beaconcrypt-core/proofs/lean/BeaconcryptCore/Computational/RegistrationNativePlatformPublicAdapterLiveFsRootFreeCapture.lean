-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide
/-! Capture root replies in private client state while each external request receives its ordinary reply. This does not yet establish correspondence of the capture to source births or ledger snapshots. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCapture
open RegistrationNativePlatformPublicAdapterLiveFsRootFree
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Captures := List (Nat × Obs)

def capture : QueryImpl (PlainSpec (n := n) (source := source) (KemSK := KemSK))
    (StateT Captures (OracleComp (Spec (n := n) (source := source) (KemSK := KemSK))))
  | .inl (.inl query) => fun past => do
      let result ← (Spec (n := n) (source := source) (KemSK := KemSK)).query (.inl (.inl query))
      pure (result.1, past ++ [(query.1, result.2)])
  | .inl (.inr query) => fun past => do
      let result ← (Spec (n := n) (source := source) (KemSK := KemSK)).query (.inl (.inr query))
      pure (result, past)
  | .inr handle => fun past => do
      let result ← (Spec (n := n) (source := source) (KemSK := KemSK)).query (.inr handle)
      pure (result, past)

/-- Each external request receives the original reply, while only private state stores observations. -/
theorem query_forget (query : (PlainSpec (n := n) (source := source) (KemSK := KemSK)).Domain) (past : Captures) :
    Prod.fst <$> (capture query).run past = hide query := by
  rcases query with ((query | query) | handle)
  · simp only [capture, hide, StateT.run, bind_pure_comp, Functor.map_map]
    rfl
  · simp only [capture, hide, StateT.run, bind_pure_comp, Functor.map_map]
    exact id_map _
  · simp only [capture, hide, StateT.run, bind_pure_comp, Functor.map_map]
    exact id_map _

/-- Erasing private capture preserves any adaptive external client's program. -/
theorem program_forget (work : OracleComp (PlainSpec (n := n) (source := source) (KemSK := KemSK)) Value) (past : Captures) :
    Prod.fst <$> (simulateQ capture work).run past = simulateQ hide work := by
  induction work using OracleComp.inductionOn generalizing past with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    calc
      (do let result ← (capture query).run past
          Prod.fst <$> (simulateQ capture (next result.1)).run result.2) =
          (Prod.fst <$> (capture query).run past) >>= fun reply => simulateQ hide (next reply) := by
        simp only [bind_map_left]
        exact bind_congr (fun result => ih result.1 result.2)
      _ = _ := by rw [query_forget]

/-- Under the actual root route, private capture is invisible to the external program. -/
theorem program_root (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp (PlainSpec (n := n) (source := source) (KemSK := KemSK)) Value) (past : Captures) :
    Prod.fst <$> simulateQ (liveRoot (E := E) setup checks) ((simulateQ capture work).run past) =
      simulateQ (plainRoot (E := E) setup checks) work := by
  rw [← simulateQ_map, program_forget, RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide.program_root]

/-- Under the word route, private capture is invisible to the external program. -/
theorem program_word (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp (PlainSpec (n := n) (source := source) (KemSK := KemSK)) Value) (past : Captures) :
    Prod.fst <$> simulateQ (liveWord (E := E) setup checks) ((simulateQ capture work).run past) =
      simulateQ (plainWord (E := E) setup checks) work := by
  rw [← simulateQ_map, program_forget, RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide.program_word]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCapture

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCapture.capture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCapture.capture

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCapture.query_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCapture.query_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCapture.program_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCapture.program_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCapture.program_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCapture.program_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCapture.program_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCapture.program_word
