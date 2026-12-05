-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealStepsLedger
/-! Original test counters and stop/escape fields stay absorbing through every actual callback. Positive admitted-test counts are derived from the initialized execution, rather than required from a caller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps
open PqxdhDeploymentSecrecy (Ledger TestState Admissible SameSession)
variable {Reader Response : Type}

/-- The actual admitted-test counter, with zero before the first admitted test. -/
def testCount (before : Ledger) : Nat := (before.test.map TestState.count).getD 0

open Classical in
/-- The next counter is determined by the original admission/session gates, independently of every draw and send reply. -/
noncomputable def nextTestCount (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (query : PqxdhDeploymentInterface.FullSpec.Domain) (before : Ledger) : Nat :=
  match query with
  | .inr (.test handle left right) =>
      if Admissible left right then
        match before.test with
        | none => 1
        | some session => if SameSession crypto codec serverKid before.transcript session.first handle
            then session.count + 1 else session.count
      else testCount before
  | _ => testCount before

/-- Every supported original ledger result has exactly its deterministic counter update, including refused sends and fresh-message failures. -/
theorem legacy_count_exact
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (query : PqxdhDeploymentInterface.FullSpec.Domain)
    (before : Ledger) (result : PqxdhDeploymentInterface.FullSpec.Range query × Ledger)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith
      draw crypto codec serverKid bounds query).run before)) :
    testCount result.2 = nextTestCount crypto codec serverKid query before := by
  cases query with
  | inl core =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith,
        StateT.run, support_map, Set.mem_image] at reached
      obtain ⟨reply, _, rfl⟩ := reached
      rfl
  | inr secrecy =>
      cases secrecy with
      | test handle left right =>
          simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith, StateT.run] at reached
          by_cases allowed : Admissible left right
          · simp only [allowed, ↓reduceIte] at reached
            cases phase : before.test with
            | none =>
                simp only [phase, mem_support_bind_iff] at reached
                obtain ⟨bit, _, reply, _, returned⟩ := reached
                have exactResult := eq_of_mem_support_pure _ returned
                subst result
                simp only [testCount, nextTestCount, phase, allowed, ↓reduceIte,
                  Option.map_some, Option.getD_some]
            | some session =>
                simp only [phase] at reached
                by_cases paired : SameSession crypto codec serverKid before.transcript session.first handle
                · simp only [paired, ↓reduceIte, mem_support_bind_iff] at reached
                  obtain ⟨reply, _, returned⟩ := reached
                  have exactResult := eq_of_mem_support_pure _ returned
                  subst result
                  simp only [testCount, nextTestCount, phase, allowed, paired, ↓reduceIte,
                    Option.map_some, Option.getD_some]
                · simp only [paired, ↓reduceIte] at reached
                  have exactResult := eq_of_mem_support_pure _ reached
                  subst result
                  simp only [testCount, nextTestCount, Ledger.record, phase, allowed, paired, ↓reduceIte,
                    Option.map_some, Option.getD_some]
          · simp only [allowed, ↓reduceIte] at reached
            have exactResult := eq_of_mem_support_pure _ reached
            subst result
            simp only [testCount, nextTestCount, Ledger.record, allowed, ↓reduceIte]
      | fresh handle length =>
          simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith, StateT.run] at reached
          by_cases bounded : bounds.min ≤ length ∧ length ≤ bounds.max
          · simp only [bounded, _root_.true_and, ↓reduceIte, mem_support_bind_iff] at reached
            obtain ⟨message, _, reply, _, returned⟩ := reached
            have exactResult := eq_of_mem_support_pure _ returned
            subst result
            rfl
          · simp only [bounded, ↓reduceIte] at reached
            have exactResult := eq_of_mem_support_pure _ reached
            subst result
            rfl

/-- The original counter update never decreases the admitted-test count. -/
theorem next_count_mono (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (query : PqxdhDeploymentInterface.FullSpec.Domain) (before : Ledger) :
    testCount before ≤ nextTestCount crypto codec serverKid query before := by
  classical
  cases query with
  | inl core => exact Nat.le_refl _
  | inr secrecy =>
      cases secrecy with
      | fresh handle length => exact Nat.le_refl _
      | test handle left right =>
          by_cases allowed : Admissible left right
          · simp only [nextTestCount, allowed, ↓reduceIte]
            cases phase : before.test with
            | none =>
                simpa only [testCount, phase, Option.map_none, Option.getD_none] using (Nat.zero_le 1)
            | some session =>
                have count : testCount before = session.count := by
                  simp only [testCount, phase, Option.map_some, Option.getD_some]
                rw [count]
                change session.count ≤ (if SameSession crypto codec serverKid before.transcript session.first handle
                  then session.count + 1 else session.count)
                split_ifs <;> omega
          · simpa only [nextTestCount, allowed, ↓reduceIte] using (Nat.le_refl (testCount before))

/-- Actual original callbacks preserve every earlier admitted-test count. -/
theorem legacy_count_mono
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (query : PqxdhDeploymentInterface.FullSpec.Domain)
    (before : Ledger) (result : PqxdhDeploymentInterface.FullSpec.Range query × Ledger)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith
      draw crypto codec serverKid bounds query).run before)) : testCount before ≤ testCount result.2 := by
  rw [legacy_count_exact draw crypto codec serverKid bounds query before result reached]
  exact next_count_mono crypto codec serverKid query before

/-- The first admitted test records count one even if its actual send returns no ciphertext. -/
theorem legacy_first_count
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (handle : PqxdhDeploymentInterface.Handle)
    (left right : Pqxdh.Bytes) (before : Ledger) (empty : before.test = none) (allowed : Admissible left right)
    (result : PqxdhDeploymentInterface.FullSpec.Range (.inr (.test handle left right)) × Ledger)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith
      draw crypto codec serverKid bounds (.inr (.test handle left right))).run before)) : testCount result.2 = 1 := by
  rw [legacy_count_exact draw crypto codec serverKid bounds (.inr (.test handle left right)) before result reached]
  simp only [nextTestCount, empty, allowed, ↓reduceIte]

/-- A stored test session has a positive attempted-test count. -/
def PositiveTest (before : Ledger) : Prop :=
  ∀ session, before.test = some session → 1 ≤ session.count

/-- The actual empty ledger supplies positive-session validity internally. -/
theorem positive_empty : PositiveTest Ledger.empty := by
  intro session impossible
  cases impossible

/-- Every supported original ledger callback preserves positive stored counts, with all zero-seal refusals retained. -/
theorem legacy_positive
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (query : PqxdhDeploymentInterface.FullSpec.Domain)
    (before : Ledger) (held : PositiveTest before) (result : PqxdhDeploymentInterface.FullSpec.Range query × Ledger)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith
      draw crypto codec serverKid bounds query).run before)) : PositiveTest result.2 := by
  classical
  intro session present
  have afterCount : testCount result.2 = session.count := by
    simp only [testCount, present, Option.map_some, Option.getD_some]
  cases old : before.test with
  | some earlier =>
      have beforeCount : testCount before = earlier.count := by
        simp only [testCount, old, Option.map_some, Option.getD_some]
      have monotone := legacy_count_mono draw crypto codec serverKid bounds query before result reached
      rw [beforeCount, afterCount] at monotone
      exact Nat.le_trans (held earlier old) monotone
  | none =>
      have phase := RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_phase
        crypto codec serverKid bounds draw query before result reached
      rw [old, present, Option.isNone_none, Option.isNone_some, Bool.true_and] at phase
      have firing : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.admitted query = true := by
        cases fired : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.admitted query with
        | false => simp only [fired, Bool.not_false, Bool.false_eq_true] at phase
        | true => rfl
      cases query with
      | inl core => simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.admitted, Bool.false_eq_true] at firing
      | inr secrecy =>
          cases secrecy with
          | fresh handle length =>
              simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.admitted, Bool.false_eq_true] at firing
          | test handle left right =>
              have allowed : Admissible left right := of_decide_eq_true firing
              have total := legacy_first_count draw crypto codec serverKid bounds handle left right before old allowed result reached
              rw [afterCount] at total
              omega

/-- A free interpretation retains the same supported underlying result; no source equality is inverted. -/
theorem supported_interpretation {j k A : Type} {queries : OracleSpec j} {target : OracleSpec k}
    (implementation : QueryImpl queries (OracleComp target)) (work : OracleComp queries A)
    (result : A) (reached : result ∈ support (simulateQ implementation work)) : result ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure value =>
      simpa only [simulateQ_pure, mem_support_pure_iff] using reached
  | query_bind query suffix ih =>
      rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at reached
      obtain ⟨reply, _, continued⟩ := reached
      rw [mem_support_bind_iff]
      exact ⟨reply, mem_support_query query reply, ih reply continued⟩

/-- The complete native wrapper preserves the original admitted-test count. -/
theorem native_count_mono
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (query : RegistrationNativeInterface.FullSpec.Domain)
    (before : RegistrationNativeLedger.State) (result : RegistrationNativeInterface.FullSpec.Range query × RegistrationNativeLedger.State)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith
      draw crypto codec serverKid bounds query).run before)) : testCount before.ledger ≤ testCount result.2.ledger := by
  cases query with
  | inl core =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith, StateT.run,
        support_map, Set.mem_image] at reached
      obtain ⟨reply, _, rfl⟩ := reached
      exact Nat.le_refl _
  | inr secrecy =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith, StateT.run,
        support_map, Set.mem_image] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      exact legacy_count_mono draw crypto codec serverKid bounds (.inr secrecy) before.ledger actual
        (supported_interpretation RegistrationNativeLedger.legacyLift _ actual called)

/-- The complete native wrapper preserves internally established positive test sessions. -/
theorem native_positive
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (query : RegistrationNativeInterface.FullSpec.Domain)
    (before : RegistrationNativeLedger.State) (held : PositiveTest before.ledger)
    (result : RegistrationNativeInterface.FullSpec.Range query × RegistrationNativeLedger.State)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith
      draw crypto codec serverKid bounds query).run before)) : PositiveTest result.2.ledger := by
  cases query with
  | inl core =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith, StateT.run,
        support_map, Set.mem_image] at reached
      obtain ⟨reply, _, rfl⟩ := reached
      exact held
  | inr secrecy =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith, StateT.run,
        support_map, Set.mem_image] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      exact legacy_positive draw crypto codec serverKid bounds (.inr secrecy) before.ledger held actual
        (supported_interpretation RegistrationNativeLedger.legacyLift _ actual called)


/-- Native counter preservation lifts through every adaptive original upper program. -/
theorem native_program_count_mono {A : Type}
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (work : OracleComp RegistrationNativeInterface.FullSpec A)
    (before : RegistrationNativeLedger.State) (result : A × RegistrationNativeLedger.State)
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith draw crypto codec serverKid bounds)
      work).run before)) : testCount before.ledger ≤ testCount result.2.ledger := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith draw crypto codec serverKid bounds)
    (fun current => testCount before.ledger ≤ testCount current.ledger) ?_ work before (Nat.le_refl _) result reached
  intro query current held actual called
  exact Nat.le_trans held (native_count_mono draw crypto codec serverKid bounds query current actual called)

/-- The actual native upper program preserves positive sessions with no supplied admission premise. -/
theorem native_program_positive {A : Type}
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (work : OracleComp RegistrationNativeInterface.FullSpec A)
    (before : RegistrationNativeLedger.State) (held : PositiveTest before.ledger)
    (result : A × RegistrationNativeLedger.State)
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith draw crypto codec serverKid bounds)
      work).run before)) : PositiveTest result.2.ledger := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith draw crypto codec serverKid bounds)
    (fun current => PositiveTest current.ledger)
    (native_positive draw crypto codec serverKid bounds) work before held result reached

/-- The original public-mode adapter and low compiler cannot decrease the real test counter. -/
theorem original_count_mono
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode).Domain)
    (before : RegistrationNativeLedger.State)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode).Range query × RegistrationNativeLedger.State)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith
      draw crypto codec serverKid bounds mode query).run before)) : testCount before.ledger ≤ testCount result.2.ledger := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith at reached
  rw [QueryImpl.apply_compose, ← QueryImpl.simulateQ_mapStateTBase_run] at reached
  exact native_program_count_mono draw crypto codec serverKid bounds
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper mode query) before result
    (supported_interpretation RegistrationNativePlatformPublicAdapterLedgerCompile.lower _ result reached)

/-- Original public-mode execution preserves positive sessions through its actual lower compiler. -/
theorem original_positive
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode).Domain)
    (before : RegistrationNativeLedger.State) (held : PositiveTest before.ledger)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode).Range query × RegistrationNativeLedger.State)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith
      draw crypto codec serverKid bounds mode query).run before)) : PositiveTest result.2.ledger := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith at reached
  rw [QueryImpl.apply_compose, ← QueryImpl.simulateQ_mapStateTBase_run] at reached
  exact native_program_positive draw crypto codec serverKid bounds
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper mode query) before held result
    (supported_interpretation RegistrationNativePlatformPublicAdapterLedgerCompile.lower _ result reached)


section Client
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG VSpec lowG scopeG)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
variable {source : RegistrationNativeMldsa.Source} {KemSK ObsT T : Type}

/-- A stateful probabilistic interpretation retains the exact supported free-program result. -/
theorem supported_state_interpretation {J A S : Type} {spec : OracleSpec J}
    (implementation : QueryImpl spec (StateT S ProbComp)) (work : OracleComp spec A)
    (before : S) (result : A × S)
    (reached : result ∈ support ((simulateQ implementation work).run before)) : result.1 ∈ support work := by
  apply OracleComp.support_simulateQ_run'_subset implementation work before
  rw [StateT.run'_eq, support_map]
  exact ⟨result, reached, rfl⟩

/-- The complete public callback commits its actual returned native counter into the same reached client. -/
theorem ledger_count_mono
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (lastOf : ObsT → Option CellService.Handle)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (before : StateG CellService.Handle source KemSK × T)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query ×
      (StateG CellService.Handle source KemSK × T))
    (reached : result ∈ support ((stack
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith draw lastOf crypto serverKid bounds)
      implementation query).run before)) :
    testCount before.1.ledger.ledger ≤ testCount result.2.1.ledger.ledger := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run,
    support_map, Set.mem_image] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact original_count_mono draw crypto _ serverKid bounds .P query before.1.ledger actual.1
    (supported_state_interpretation (stack (lowG lastOf (scopeG query before.1)) implementation) _ before actual called)

/-- Positive sessions remain valid after every actual public callback, without a lower-state frame premise. -/
theorem ledger_positive
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (lastOf : ObsT → Option CellService.Handle)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (before : StateG CellService.Handle source KemSK × T) (held : PositiveTest before.1.ledger.ledger)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query ×
      (StateG CellService.Handle source KemSK × T))
    (reached : result ∈ support ((stack
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith draw lastOf crypto serverKid bounds)
      implementation query).run before)) : PositiveTest result.2.1.ledger.ledger := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run,
    support_map, Set.mem_image] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact original_positive draw crypto _ serverKid bounds .P query before.1.ledger held actual.1
    (supported_state_interpretation (stack (lowG lastOf (scopeG query before.1)) implementation) _ before actual called)

end Client

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.testCount' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.testCount

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.nextTestCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.nextTestCount

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_count_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_count_exact

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_count_exact includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.testCount,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.nextTestCount,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.next_count_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.next_count_mono

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.next_count_mono includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.nextTestCount,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.testCount]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_count_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_count_mono

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_count_mono includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_count_exact,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.next_count_mono]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_first_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_first_count

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_first_count includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_count_exact]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.PositiveTest' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.PositiveTest

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.positive_empty' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.positive_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_positive

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_positive includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_count_mono,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_first_count,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.ledger_phase]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.supported_interpretation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.supported_interpretation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.supported_interpretation includes [
  simulateQ_spec_query]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_count_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_count_mono

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_count_mono includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_count_mono,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.supported_interpretation]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_positive

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_positive includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_positive,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.supported_interpretation]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_program_count_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_program_count_mono

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_program_count_mono includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_count_mono,
  OracleComp.simulateQ_run_preserves_inv_of_query]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_program_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_program_positive

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_program_positive includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_positive,
  OracleComp.simulateQ_run_preserves_inv_of_query]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.original_count_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.original_count_mono

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.original_count_mono includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_program_count_mono,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.supported_interpretation]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.original_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.original_positive

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.original_positive includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_program_positive,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.supported_interpretation]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.supported_state_interpretation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.supported_state_interpretation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.supported_state_interpretation includes [
  OracleComp.support_simulateQ_run'_subset]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_count_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_count_mono

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_count_mono includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.original_count_mono,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.supported_state_interpretation,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_positive

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_positive includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.original_positive,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.supported_state_interpretation,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run]
