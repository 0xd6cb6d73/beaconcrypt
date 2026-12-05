-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryLower
/-! The actual probabilistic capacity service is an explicit internal effect of the corrected ordinary World. The complete static canonical execution occurs before its public length-only allocator gate, while every source primitive counter, kernel, cache, attempted frame and persistent P remains exact. This macro introduces no allocator assumption: its interpretation is the original configured stateful probabilistic routine. Its allocation/work costs remain separate from the original World query ledger. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAllocation
open PqxdhRecordLiftInterface (WorldSpec)
open RegistrationNativePlatformOrdinaryLower (terminal)
open RegistrationNativePlatformOrdinaryGate (gate)
variable {n : Nat} {P E A I KemSK Reader Response : Type} {base : OracleSpec I}

abbrev Spec (n : Nat) (E : Type) := WorldSpec n + (Nat →ₒ core.result.Result Unit E)

def original : QueryImpl (WorldSpec n) (OracleComp (Spec n E)) :=
  fun query => (Spec n E).query (.inl query)
def allocation : QueryImpl (Nat →ₒ core.result.Result Unit E) (OracleComp (Spec n E)) :=
  fun size => (Spec n E).query (.inr size)

def compile : QueryImpl (WorldSpec n) (OracleComp (Spec n E)) :=
  terminal original allocation

private theorem gate_simulate {m : Type → Type} [Monad m] [LawfulMonad m]
    (implementation : QueryImpl (Spec n E) m) {V : Type} (size : V → Nat) (output : Option V) :
    simulateQ implementation (gate (allocation (n := n) (E := E)) size output) =
      gate (fun size => implementation (.inr size)) size output := by
  cases output with
  | none => exact simulateQ_pure _ _
  | some value =>
    simp only [gate, allocation, simulateQ_bind, simulateQ_spec_query]
    apply bind_congr
    intro result
    cases result <;> exact simulateQ_pure _ _

private theorem compile_simulate {m : Type → Type} [Monad m] [LawfulMonad m]
    (implementation : QueryImpl (Spec n E) m) (query : (WorldSpec n).Domain) :
    simulateQ implementation (compile query) =
      terminal (fun query => implementation (.inl query)) (fun size => implementation (.inr size)) query := by
  rcases query with created | (effect | ((pair | raw) | ⟨owner, send | raw⟩))
  all_goals simp only [compile, terminal, original, simulateQ_spec_query]
  all_goals simp only [simulateQ_bind, simulateQ_spec_query]
  all_goals apply bind_congr
  all_goals intro output
  all_goals exact gate_simulate implementation _ output

noncomputable def implementation (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder) :
    QueryImpl (Spec n E) (RegistrationNativePlatformOrdinaryWorld.M n P)
  | .inl query => RegistrationNativePlatformOrdinaryWorld.liftWorld
      (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical codec) route query)
  | .inr size => StateT.lift (reserve size)

/-- Every actual corrected query is one unchanged private canonical World request followed by its genuine public capacity effect when reached. -/
theorem query (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (selected : (WorldSpec n).Domain) :
    simulateQ (implementation setup codec reserve route) (compile selected) =
      RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route selected := by
  rw [compile_simulate]
  exact (RegistrationNativePlatformOrdinaryLower.actual_query setup codec reserve route selected).symm

/-- The same exact private source World and persistent platform survive the entire adaptive probabilistic-allocation client; no counter is projected or reset. -/
theorem program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) :
    simulateQ (implementation setup codec reserve route) (simulateQ compile work) =
      simulateQ (RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route) work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext selected
  exact query setup codec reserve route selected

def isSend : (WorldSpec n).Domain → Bool
  | .inr (.inr (.inl (.inl _))) | .inr (.inr (.inr (_, .inl _))) => true
  | _ => false

/-- A source record send requests public capacity at most once; every original refusal and non-send has zero allocator calls. -/
theorem allocation_bound (selected : (WorldSpec n).Domain) :
    (compile (E := E) selected).IsQueryBoundP (fun query => query.isRight = true) (if isSend selected then 1 else 0) := by
  rcases selected with created | (effect | ((pair | raw) | ⟨owner, send | raw⟩))
  all_goals try (solve | simp [compile, terminal, original, isSend])
  all_goals simp only [compile, terminal, original, isSend, ite_true]
  all_goals rw [isQueryBoundP_query_bind_iff]
  all_goals refine ⟨Or.inl (by simp), fun output => ?_⟩
  all_goals cases output with
  | none => trivial
  | some value =>
      simp only [gate, allocation]
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr (by simp), fun result => by cases result <;> trivial⟩

/-- All attempted-send allocation gates are charged to the same original source send cap, even when the real allocator refuses. -/
theorem program_allocation_bound (work : OracleComp (WorldSpec n) A) (cap : Nat)
    (bounded : work.IsQueryBoundP (fun query => isSend query = true) cap) :
    (simulateQ (compile (E := E)) work).IsQueryBoundP (fun query => query.isRight = true) cap := by
  apply bounded.simulateQ_of_step
  · intro selected send
    simpa only [send, ite_true] using allocation_bound (E := E) selected
  · intro selected other
    simpa only [other, Bool.false_eq_true, ite_false] using allocation_bound (E := E) selected

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAllocation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAllocation.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAllocation.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAllocation.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAllocation.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAllocation.allocation_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAllocation.allocation_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAllocation.program_allocation_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAllocation.program_allocation_bound
