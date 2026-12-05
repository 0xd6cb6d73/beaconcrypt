-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationAgreementSourceFuel
import BeaconcryptCore.PanicFreedom.KeyAgreement
import VCVio.OracleComp.QueryTracking.QueryBound
/-! The actual agreement request tree makes at most one root derivation, for every initial phase and every primitive reply. A source-stage potential pays each counted call before resuming; optional rejection, Rust failure/divergence and terminal stuttering retain their true prefixes. These are algorithm-call caps, separate from primitive execution costs and recipient-correctness probabilities. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationAgreementRootBounds

open RegistrationAgreementExecutor

def counted : Request → Prop
  | .root _ => True
  | _ => False

instance (query : Request) : Decidable (counted query) := by
  cases query <;> simp only [counted] <;> infer_instance

def budget (phase : agreement.AgreementEffect) : Nat := min 1 (rank phase)

def spent : agreement.AgreementEffect → Nat
  | .RootKdf _ => 1
  | _ => 0

/-- A root-stage potential has only one unit, independently of fuel or optional primitive replies. -/
theorem budget_le_one (phase : agreement.AgreementEffect) : budget phase ≤ 1 := Nat.min_le_left _ _

/-- The actual rank-one root stage spends the last unit; every other actual transition is free and monotone. -/
theorem progress {initial final : agreement.AgreementEffect} (edge : Step initial final) :
    budget final ≤ budget initial - spent initial := by
  have monotone : rank final ≤ rank initial := by
    rcases step_progress edge with smaller | ⟨beforeZero, afterZero⟩ <;> omega
  cases initial with
  | RootKdf pending =>
    have zero : rank final = 0 := by
      rcases step_progress edge with smaller | ⟨beforeZero, afterZero⟩
      · change rank final < 1 at smaller
        omega
      · exact afterZero
    change min 1 (rank final) ≤ 1 - 1
    rw [zero]
    decide
  | _ => simp only [budget, spent, Nat.sub_zero]; omega

theorem spent_le_one (phase : agreement.AgreementEffect) : spent phase ≤ 1 := by
  cases phase <;> simp only [spent] <;> omega

theorem spent_le_budget (phase : agreement.AgreementEffect) : spent phase ≤ budget phase := by
  cases phase <;> simp [spent, budget, rank]

private theorem callback_bound (fuel : Nat) (phase : agreement.AgreementEffect)
    (query : Request) (resume : Spec.Range query → RustM agreement.AgreementEffect)
    (edge : ∀ reply next, resume reply = .ok next → Step phase next)
    (charge : counted query ↔ spent phase = 1)
    (continued : ∀ next, (drive fuel next).IsQueryBoundP (counted) (budget next)) :
    IsQueryBoundP (do
      let reply ← (Spec.query query : OracleComp Spec _)
      continueWith (resume reply) (drive fuel)) (counted) (budget phase) := by
  classical
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨?_, fun reply => ?_⟩
  · by_cases called : counted query
    · right
      have paid := spent_le_budget phase
      rw [charge.mp called] at paid
      omega
    · exact .inl called
  · cases resumed : resume reply with
    | fail error | div => trivial
    | ok next =>
        apply (continued next).mono
        have decreases := progress (edge reply next resumed)
        by_cases called : counted query
        · rw [ite_eq_left called]
          rwa [charge.mp called] at decreases
        · rw [ite_eq_right called]
          have free : spent phase = 0 := by
            have cap := spent_le_one phase
            have absent : spent phase ≠ 1 := fun one => called (charge.mpr one)
            omega
          simpa only [free, Nat.sub_zero] using decreases

theorem drive_bound (fuel : Nat) (phase : agreement.AgreementEffect) :
    (drive fuel phase).IsQueryBoundP (counted) (budget phase) := by
  induction fuel generalizing phase with
  | zero => trivial
  | succ fuel ih =>
      cases phase with
      | Rejected aborted | ServerComplete completed | BeaconComplete completed =>
          simp only [drive, step, continueWith, pure_bind]
          exact ih _
      | ConvertPublic pending =>
          simp only [drive, step]
          cases requested : pending.public_key with
          | fail error | div => simp only [continueWith, pure_bind]; trivial
          | ok request =>
              simp only [continueWith, bind_assoc, pure_bind]
              apply callback_bound fuel (.ConvertPublic pending) (.convertPublic request) pending.resume
              · intro reply next resumed
                exact .convertPublic pending request reply next requested resumed
              · simp [counted, spent]
              · exact ih
      | ConvertSecret pending =>
          simp only [drive, step]
          cases requested : pending.secret_role with
          | fail error | div => simp only [continueWith, pure_bind]; trivial
          | ok request =>
              simp only [continueWith, bind_assoc, pure_bind]
              apply callback_bound fuel (.ConvertSecret pending) (.convertSecret request) pending.resume
              · intro reply next resumed
                exact .convertSecret pending request reply next requested resumed
              · simp [counted, spent]
              · exact ih
      | GenerateEphemeral pending =>
          simp only [drive, step]
          cases requested : pending.role with
          | fail error | div => simp only [continueWith, pure_bind]; trivial
          | ok request =>
              simp only [continueWith, bind_assoc, pure_bind]
              apply callback_bound fuel (.GenerateEphemeral pending) (.generate request) pending.resume
              · intro reply next resumed
                exact .generate pending request reply next requested resumed
              · simp [counted, spent]
              · exact ih
      | Encapsulate pending =>
          simp only [drive, step]
          cases requested : pending.public_key with
          | fail error | div => simp only [continueWith, pure_bind]; trivial
          | ok request =>
              simp only [continueWith, bind_assoc, pure_bind]
              apply callback_bound fuel (.Encapsulate pending) (.encapsulate request) pending.resume
              · intro reply next resumed
                exact .encapsulate pending request reply next requested resumed
              · simp [counted, spent]
              · exact ih
      | Decapsulate pending =>
          simp only [drive, step]
          cases requested : pending.ciphertext with
          | fail error | div => simp only [continueWith, pure_bind]; trivial
          | ok request =>
              simp only [continueWith, bind_assoc, pure_bind]
              apply callback_bound fuel (.Decapsulate pending) (.decapsulate request) pending.resume
              · intro reply next resumed
                exact .decapsulate pending request reply next requested resumed
              · simp [counted, spent]
              · exact ih
      | Dh pending =>
          simp only [drive, step]
          cases requested : pending.request with
          | fail error | div => simp only [continueWith, pure_bind]; trivial
          | ok request =>
              simp only [continueWith, bind_assoc, pure_bind]
              apply callback_bound fuel (.Dh pending) (.dh request) pending.resume
              · intro reply next resumed
                exact .dh pending request reply next requested resumed
              · simp [counted, spent]
              · exact ih
      | RootKdf pending =>
          simp only [drive, step]
          cases requested : pending.request with
          | fail error | div => simp only [continueWith, pure_bind]; trivial
          | ok request =>
              simp only [continueWith, bind_assoc, pure_bind]
              apply callback_bound fuel (.RootKdf pending) (.root request) pending.resume
              · intro reply next resumed
                exact .root pending request reply next requested resumed
              · simp [counted, spent]
              · exact ih


theorem drive_one (fuel : Nat) (phase : agreement.AgreementEffect) :
    (drive fuel phase).IsQueryBoundP (counted) 1 :=
  (drive_bound fuel phase).mono (budget_le_one phase)

theorem server (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) :
    (RegistrationAgreementExecutor.server control status authenticated).IsQueryBoundP (counted) 1 := by
  unfold RegistrationAgreementExecutor.server
  cases initial : agreement.begin_server_agreement control status authenticated with
  | fail error | div => trivial
  | ok phase => exact drive_one 9 phase

theorem beacon (authenticated : registration.AuthenticatedResponse) :
    (RegistrationAgreementExecutor.beacon authenticated).IsQueryBoundP (counted) 1 := by
  unfold RegistrationAgreementExecutor.beacon
  cases initial : agreement.begin_beacon_agreement authenticated with
  | fail error | div => trivial
  | ok phase => exact drive_one 9 phase

end BeaconcryptCore.Computational.RegistrationAgreementRootBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationAgreementRootBounds.budget_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAgreementRootBounds.budget_le_one

/-- info: 'BeaconcryptCore.Computational.RegistrationAgreementRootBounds.progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAgreementRootBounds.progress

/-- info: 'BeaconcryptCore.Computational.RegistrationAgreementRootBounds.spent_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAgreementRootBounds.spent_le_one

/-- info: 'BeaconcryptCore.Computational.RegistrationAgreementRootBounds.spent_le_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAgreementRootBounds.spent_le_budget

/-- info: 'BeaconcryptCore.Computational.RegistrationAgreementRootBounds.drive_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAgreementRootBounds.drive_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationAgreementRootBounds.drive_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAgreementRootBounds.drive_one

/-- info: 'BeaconcryptCore.Computational.RegistrationAgreementRootBounds.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAgreementRootBounds.server

/-- info: 'BeaconcryptCore.Computational.RegistrationAgreementRootBounds.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAgreementRootBounds.beacon
