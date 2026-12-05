-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison
/-! The network monitor never reads its private application history to choose any later command, reply or challenge admission. Forgetting that history preserves every public transcript entry, both challenge alternatives, availability and the frozen public target. Exact Finish results remain in the real private trace. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Spec OrdinarySpec)

def project (before : Monitor) : Monitor := { before with application := [] }

/-- This observer preserves the exact public target, frozen prefix, token availability and network transcript. -/
theorem retained (before : Monitor) :
    (project before).available = before.available ∧ (project before).selected = before.selected ∧
      (project before).transcript = before.transcript := ⟨rfl, rfl, rfl⟩

/-- Repeatedly forgetting private application history has no additional effect. -/
theorem idempotent (before : Monitor) : project (project before) = project before := rfl

/-- Every literal ordinary monitor callback retains its network reply and complete public monitor, including malformed or repeated Finish. -/
theorem ordinary_source (query : OrdinarySpec.Domain) (before : Monitor) :
    Prod.map id project <$> (ordinary query).run before =
      Prod.map id project <$> (ordinary query).run (project before) := by
  rcases query with coin | command
  · simp only [ordinary, StateT.run, network, Functor.map_map, Prod.map, id_eq, recordOrdinary, project]
  · cases command <;>
      simp only [ordinary, StateT.run, network, Functor.map_map, Prod.map, id_eq, recordOrdinary, project,
        map_bind, map_pure]

/-- Actual admission keeps both alternatives and the original one-use/public-availability gate, independent of any earlier private application. -/
theorem challenge_source (bit : Bool) (session : Nat) (left right : Slice U8) (before : Monitor) :
    Prod.map id project <$> (challenge bit session left right).run before =
      Prod.map id project <$> (challenge bit session left right).run (project before) := by
  by_cases admitted : !before.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
  · simp only [challenge, StateT.run, project, admitted, and_self, ite_true, map_bind, map_pure, Prod.map, id_eq]
  · simp only [challenge, StateT.run, project, admitted, ite_false, map_pure, Prod.map, id_eq]

/-- Every actual initial-payload monitor query has this same public-state quotient. -/
theorem query_source (bit : Bool) (query : Spec.Domain) (before : Monitor) :
    Prod.map id project <$> (handler bit query).run before =
      Prod.map id project <$> (handler bit query).run (project before) := by
  rcases query with ordinary | ⟨session, left, right⟩
  · exact ordinary_source ordinary before
  · exact challenge_source bit session left right before

noncomputable def quotient (bit : Bool) : QueryImpl Spec (StateT Monitor (OracleComp Native)) :=
  fun query before => Prod.map id project <$> (handler bit query).run before

/-- The full adaptive actual monitor compiles through this public quotient without revealing or consulting any stored legitimate application output. -/
theorem program_source {A : Type} (bit : Bool) (work : OracleComp Spec A) (before : Monitor) :
    Prod.map id project <$> compile bit work before =
      (simulateQ (quotient bit) work).run (project before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ project (query_source bit) work before

/-- The final declared network observation is exactly invariant under forgetting the private application history. -/
theorem public_result {A : Type} (publication : RegistrationNativeExperiment.Public) (answer : A) (before : Monitor) :
    RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.publicResult (publication, (answer, project before)) =
      RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.publicResult (publication, (answer, before)) := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.retained' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.retained
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.idempotent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.idempotent
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.ordinary_source' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.ordinary_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.challenge_source' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.challenge_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.query_source' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.query_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.program_source' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.program_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.public_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.public_result
