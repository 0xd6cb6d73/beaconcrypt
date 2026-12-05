-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin

/-! The copied ledger enters its tested phase on every first admitted test, including a refused send. It never leaves that phase. All nontriggering branches ignore the supplied bit draw, and the original low/read callbacks preserve the separate entering ledger until its actual result is committed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest
open PqxdhDeploymentSecrecy (Ledger TestState Admissible)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger (ledgerImplWith drawConst)
variable {Reader Response : Type}

open Classical in
/-- Exactly the original equal, nonempty byte-list admission test at the secrecy ledger. -/
noncomputable def admitted : PqxdhDeploymentInterface.FullSpec.Domain → Bool
  | .inr (.test _ left right) => decide (Admissible left right)
  | _ => false

variable (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)

/-- Once a test exists, every original callback is independent of the new-test draw. -/
theorem ledger_after (left right : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (query : PqxdhDeploymentInterface.FullSpec.Domain) (before : Ledger) (session : TestState)
    (present : before.test = some session) :
    (ledgerImplWith left crypto codec serverKid bounds query).run before =
      (ledgerImplWith right crypto codec serverKid bounds query).run before := by
  cases query with
  | inl core => rfl
  | inr secrecy =>
      cases secrecy with
      | test handle l r => simp only [ledgerImplWith, StateT.run, present]
      | fresh handle length => rfl

/-- A nonadmitted callback is independent of the draw in either ledger phase. -/
theorem ledger_quiet (left right : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (query : PqxdhDeploymentInterface.FullSpec.Domain) (before : Ledger)
    (quiet : admitted query = false) :
    (ledgerImplWith left crypto codec serverKid bounds query).run before =
      (ledgerImplWith right crypto codec serverKid bounds query).run before := by
  cases query with
  | inl core => rfl
  | inr secrecy =>
      cases secrecy with
      | test handle l r =>
          have denied : ¬ Admissible l r := of_decide_eq_false quiet
          simp only [ledgerImplWith, denied, ite_false]
      | fresh handle length => rfl

/-- Every supported original callback leaves the tested phase exactly when a first admitted test is entered. -/
theorem ledger_phase (draw : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (query : PqxdhDeploymentInterface.FullSpec.Domain) (before : Ledger)
    (result : PqxdhDeploymentInterface.FullSpec.Range query × Ledger)
    (reached : result ∈ support ((ledgerImplWith draw crypto codec serverKid bounds query).run before)) :
    result.2.test.isNone = (before.test.isNone && !admitted query) := by
  classical
  cases query with
  | inl core =>
      simp only [ledgerImplWith, StateT.run, support_map] at reached
      obtain ⟨answer, _, rfl⟩ := reached
      simp only [Ledger.record, admitted, Bool.not_false, Bool.and_true]
  | inr secrecy =>
      cases secrecy with
      | test handle l r =>
          by_cases allowed : Admissible l r
          · cases phase : before.test with
            | none =>
                simp only [ledgerImplWith, StateT.run, ite_eq_left allowed, phase, support_bind,
                  support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at reached
                obtain ⟨bit, _, answer, _, rfl⟩ := reached
                simp only [admitted, allowed, decide_true, Bool.not_true, Bool.and_false,
                  Option.isNone_some]
            | some session =>
                by_cases same : PqxdhDeploymentSecrecy.SameSession crypto codec serverKid
                  before.transcript session.first handle
                · simp only [ledgerImplWith, StateT.run, ite_eq_left allowed, phase, ite_eq_left same,
                    support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at reached
                  obtain ⟨answer, _, rfl⟩ := reached
                  simp only [Option.isNone_some, Bool.false_and]
                · simp only [ledgerImplWith, StateT.run, ite_eq_left allowed, phase, ite_eq_right same,
                    support_pure, Set.mem_singleton_iff] at reached
                  subst result
                  simp only [Ledger.record, phase, Option.isNone_some, Bool.false_and]
          · simp only [ledgerImplWith, StateT.run, ite_eq_right allowed, support_pure,
              Set.mem_singleton_iff] at reached
            subst result
            simp only [admitted, allowed, decide_false, Bool.not_false, Bool.and_true]
            rfl
      | fresh handle length =>
          by_cases fits : bounds.min ≤ length ∧ length ≤ bounds.max
          · simp only [ledgerImplWith, StateT.run, ite_eq_left fits, support_bind, support_pure,
              Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at reached
            obtain ⟨message, _, answer, _, rfl⟩ := reached
            simp only [admitted, Bool.not_false, Bool.and_true]
            rfl
          · simp only [ledgerImplWith, StateT.run, ite_eq_right fits, support_pure,
              Set.mem_singleton_iff] at reached
            subst result
            simp only [admitted, Bool.not_false, Bool.and_true]
            rfl

private theorem source_result {J T A : Type} {spec : OracleSpec J}
    (implementation : QueryImpl spec (StateT T ProbComp)) (work : OracleComp spec A)
    (before : T) (result : A × T)
    (reached : result ∈ support ((simulateQ implementation work).run before)) :
    result.1 ∈ support work := by
  apply OracleComp.support_simulateQ_run'_subset implementation work before
  rw [StateT.run'_eq, support_map]
  exact ⟨result, reached, rfl⟩

/-- The same original ledger phase law holds after any real stateful interpretation, keeping its entire lower state. -/
theorem ledger_interpreted_phase {T : Type}
    (implementation : QueryImpl PqxdhDeploymentInterface.Spec (StateT T ProbComp))
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (query : PqxdhDeploymentInterface.FullSpec.Domain) (before : Ledger) (lowerBefore : T)
    (result : (PqxdhDeploymentInterface.FullSpec.Range query × Ledger) × T)
    (reached : result ∈ support ((simulateQ implementation
      ((ledgerImplWith draw crypto codec serverKid bounds query).run before)).run lowerBefore)) :
    result.1.2.test.isNone = (before.test.isNone && !admitted query) :=
  ledger_phase crypto codec serverKid bounds draw query before result.1
    (source_result implementation _ lowerBefore result reached)

open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
variable {Root ObsT T : Type} {source : RegistrationNativeMldsa.Source} {KemSK : Type}

/-- The original one-view/one-low callback preserves its entering ledger for every supported actual reply. -/
theorem low_source_ledger (lastOf : ObsT → Option Root)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : StateG Root source KemSK)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × StateG Root source KemSK)
    (reached : result ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG lastOf scope query).run before)) :
    result.2.ledger = before.ledger := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG, StateT.run,
    support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at reached
  obtain ⟨seen, _, answer, _, rfl⟩ := reached
  rfl

/-- Every actual lower Word interpretation retains the same low callback ledger, with its own full reached state. -/
theorem low_ledger_frame (lastOf : ObsT → Option Root)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (implementation : QueryImpl (VSpec Root ObsT source KemSK) (StateT T ProbComp))
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : StateG Root source KemSK × T)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × (StateG Root source KemSK × T))
    (reached : result ∈ support ((stack
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG lastOf scope)
      implementation query).run before)) :
    result.2.1.ledger = before.1.ledger := by
  rw [stack_apply] at reached
  simp only [support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact low_source_ledger lastOf scope query before.1 actual.1
    (source_result implementation _ before.2 actual called)

/-- An entire adaptive lowered program retains the separate client ledger until the actual outer ledger commits. -/
theorem low_program_ledger_frame {A : Type} (lastOf : ObsT → Option Root)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (implementation : QueryImpl (VSpec Root ObsT source KemSK) (StateT T ProbComp))
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : StateG Root source KemSK × T) (result : A × (StateG Root source KemSK × T))
    (reached : result ∈ support ((simulateQ (stack
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG lastOf scope) implementation)
      work).run before)) :
    result.2.1.ledger = before.1.ledger := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      rfl
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        support_bind, Set.mem_iUnion, exists_prop] at reached
      obtain ⟨actual, called, continued⟩ := reached
      exact (ih actual.1 actual.2 continued).trans
        (low_ledger_frame lastOf scope implementation query before actual called)

/-- Original live-read policy, refusal and actual KEM replies update history or flag while retaining the same ledger. -/
theorem read_source_ledger (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateG Root source KemSK)
    (result : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) ×
      StateG Root source KemSK)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readG
      (ObsT := ObsT) refused request).run before)) :
    result.2.ledger = before.ledger := by
  change result ∈ support ((do
    let reply ← (VSpec Root ObsT source KemSK).query (.read before.ledger.ledger.transcript request)
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK refused request before reply) :
      OracleComp (VSpec Root ObsT source KemSK) _) at reached
  simp only [support_bind, Set.mem_iUnion, exists_prop] at reached
  obtain ⟨reply, _, reached⟩ := reached
  cases reply with
  | policy | stopped | value reply =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK,
        support_pure, Set.mem_singleton_iff] at reached
      subst result
      rfl
  | kem handle =>
      cases handle with
      | none =>
          simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, pure_bind,
            support_pure, Set.mem_singleton_iff] at reached
          subst result
          rfl
      | some handle =>
          by_cases excluded : refused = some handle
          · simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK,
              ite_eq_left excluded, pure_bind, support_pure, Set.mem_singleton_iff] at reached
            subst result
            rfl
          · simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK,
              ite_eq_right excluded, support_bind, support_pure, Set.mem_iUnion,
              Set.mem_singleton_iff, exists_prop] at reached
            obtain ⟨answer, _, rfl⟩ := reached
            rfl

/-- Stateful execution of the literal read program preserves its same entering ledger and all actual lower effects. -/
theorem read_ledger_frame (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (implementation : QueryImpl (VSpec Root ObsT source KemSK) (StateT T ProbComp))
    (before : StateG Root source KemSK) (lowerBefore : T)
    (result : (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) ×
      StateG Root source KemSK) × T)
    (reached : result ∈ support ((simulateQ implementation
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readG refused request).run before)).run lowerBefore)) :
    result.1.2.ledger = before.ledger :=
  read_source_ledger refused request before result.1
    (source_result implementation _ lowerBefore result reached)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_after

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_interpreted_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_interpreted_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.low_source_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.low_source_ledger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.low_ledger_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.low_ledger_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.low_program_ledger_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.low_program_ledger_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.read_source_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.read_source_ledger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.read_ledger_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.read_ledger_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.admitted excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_after excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_quiet excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_phase excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_interpreted_phase includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_phase, OracleComp.support_simulateQ_run'_subset]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.low_source_ledger excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.low_ledger_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.low_source_ledger]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.low_program_ledger_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.low_ledger_frame]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.read_source_ledger excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.read_ledger_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.read_source_ledger]
