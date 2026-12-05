-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.PqxdhServerAuthAttempt
import BeaconcryptCore.Computational.PqxdhDeploymentServerAuth

/-!
# The Server-authentication bound with retried registration responses

With retried registration responses (`PqxdhServerAuthAttempt`), every finish attempt that decodes reads the transcript hash once before the verification gate, so the transcript-hash collision term must count attempts. This module states the R1 Server-authentication bound for the retried experiment with an explicit attempt budget `qFinish`, the number of finish attempts the adversary may make (the existing cap `PqxdhServerAuthJointIdentityDhBudget.IsFinish`).

- `attemptReads Q qHash qFinish = qHash + qFinish + 2·Q + 2` counts the BLAKE2b reads of one retried run: the adversary's `qHash` queries, one transcript read per finish attempt (at most `qFinish`), two per consumed Server token and two for the Beacon's verified finish. It replaces `PqxdhServerAuthTranscriptCollision.reads Q qHash = qHash + 2·Q + 2`, the count of the single-shot experiment, and equals it at `qFinish = 0` (`attemptReads_zero`). `attemptTerm Q qHash qFinish = C(attemptReads Q qHash qFinish, 2)/2^512`.
- `wrap_budget`, `wrap_coins`, `wrap_finish`, `wrap_total`: the wrapper of `PqxdhServerAuthAttempt.wrap` makes the adversary's accepts, table HMACs and coins, at most `qHash + qFinish` BLAKE2b queries, at most `qFinish` finishes and at most `qTotal + qFinish` queries in all.
- `attempt_collision`: on the final cache of the retried experiment the collision probability is at most `attemptTerm Q qHash qFinish`.
- `attemptBound` is the complete bound: `PqxdhDeploymentServerAuth.serverAuthBound` evaluated at the wrapped adversary with hash budget `qHash + qFinish`. Its Gap-DH, accept-collision (`C(Q,2)·64/2^256`), record, schedule and joint-signature terms keep their multiplicities (at most one verified response per Beacon, so the Beacon's root derivation, decapsulation and DH still run at most once); the only change of multiplicity is the transcript-hash term `attemptTerm Q qHash qFinish` (`attemptBound_eq`). Because every rejected attempt draws one transcript digest from the lazily sampled oracle, the uniform-coin budget of the record reductions, `entryReductionBudget caps qCoin Q qHash qH`, is likewise evaluated at `qHash + qFinish`.
- `attempt_authentication_with_resources`: the R1 session or decoded-record failure, or a collision of the final BLAKE2b cache, in the production-order game run by the wrapped adversary, has probability at most `attemptBound`, with the bills of every reduction in that bound; and under the Phase 1 read-back contract that game's experiment is exactly the retried experiment (`PqxdhServerAuthAttempt.attempt_simulation`).

The hypotheses are the existing ones of `PqxdhServerAuthCommonAuthentication.collision_authentication_with_resources`, the attempt cap and, for the identification with the retried experiment, the approved Phase 1 read-back contract. No new assumption is used.
-/

open OracleComp OracleSpec ENNReal
set_option autoImplicit false
set_option warningAsError true

namespace BeaconcryptCore.Computational.PqxdhServerAuthAttemptBound
open PqxdhServerAuthExperiment PqxdhServerAuthEntryFactor PqxdhServerAuthSourceCosts
open PqxdhServerAuthBodyCosts PqxdhServerAuthGapDh PqxdhServerAuthAssumptions
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhEd25519EufCma CtxNonceAeadIntCtxt
open PqxdhServerAuthAttempt
open PqxdhServerAuthJointIdentityDhBudget (IsFinish)
variable {ι KemSK Reader Response : Type} {baseSpec : OracleSpec ι}

/-! ## The count and the term -/

/-- The BLAKE2b reads of one retried run: `qHash` adversary queries, one transcript read per finish attempt (at most `qFinish`), two per consumed Server token (at most `Q`) and two for the Beacon's verified finish. -/
def attemptReads (Q qHash qFinish : Nat) : Nat := qHash + qFinish + 2 * Q + 2

/-- The explicit birthday term of the transcript-hash collision with retried responses. -/
noncomputable def attemptTerm (Q qHash qFinish : Nat) : ℝ := ((attemptReads Q qHash qFinish).choose 2 : ℝ) / 2 ^ 512

/-- The attempt count is the single-shot count with the hash budget raised by the attempts. -/
theorem attemptReads_eq (Q qHash qFinish : Nat) :
    attemptReads Q qHash qFinish = PqxdhServerAuthTranscriptCollision.reads Q (qHash + qFinish) := rfl

/-- Without attempts the count is the single-shot count `qHash + 2·Q + 2`. -/
theorem attemptReads_zero (Q qHash : Nat) :
    attemptReads Q qHash 0 = PqxdhServerAuthTranscriptCollision.reads Q qHash := rfl

/-- The attempt term is the single-shot term with the hash budget raised by the attempts. -/
theorem attemptTerm_eq (Q qHash qFinish : Nat) :
    attemptTerm Q qHash qFinish = PqxdhServerAuthTranscriptCollision.term Q (qHash + qFinish) := rfl

/-! ## Query counts of the wrapped adversary -/

/-- A query bound for two predicates bounds their disjunction by the sum. -/
theorem isQueryBoundP_or {κ α : Type} {spec : OracleSpec κ} (p q : κ → Prop) [DecidablePred p] [DecidablePred q]
    (oa : OracleComp spec α) (n m : Nat) (left : oa.IsQueryBoundP p n) (right : oa.IsQueryBoundP q m) :
    oa.IsQueryBoundP (fun query => p query ∨ q query) (n + m) := by
  induction oa using OracleComp.inductionOn generalizing n m with
  | pure value => trivial
  | query_bind query next ih =>
      rw [isQueryBoundP_query_bind_iff] at left right ⊢
      have leftPos := left.1
      have rightPos := right.1
      refine ⟨?_, fun reply => (ih reply _ _ (left.2 reply) (right.2 reply)).mono ?_⟩
      · rcases leftPos with absent | positive
        · rcases rightPos with absent' | positive'
          · exact Or.inl fun found => found.elim absent absent'
          · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      · by_cases hp : p query <;> by_cases hq : q query <;>
          simp only [hp, hq, ite_true, ite_false, or_self, or_true, or_false, not_true_eq_false,
            false_or] at leftPos rightPos ⊢ <;> omega

/-- Every program has no query satisfying an empty predicate. -/
theorem isQueryBoundP_false {κ α : Type} {spec : OracleSpec κ} (oa : OracleComp spec α) :
    oa.IsQueryBoundP (fun _ => False) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl id, fun _ => by simp⟩

/-- A total query bound is a bound for the always-true predicate. -/
theorem isTotalQueryBound_iff_true {κ α : Type} {spec : OracleSpec κ} (oa : OracleComp spec α) (n : Nat) :
    oa.IsTotalQueryBound n ↔ oa.IsQueryBoundP (fun _ => True) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure value => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | query_bind query next ih =>
      rw [isTotalQueryBound_query_bind_iff, isQueryBoundP_query_bind_iff]
      simp only [not_true_eq_false, false_or, ite_true]
      exact and_congr Iff.rfl (forall_congr' fun reply => ih reply (n - 1))

/-- A stateful simulation whose every step makes at most one target query per matching source predicate (two predicates, counted separately) is bounded by the sum of the two source bounds. -/
theorem simulate_two {κ κ' σ α : Type} {spec : OracleSpec κ} {spec' : OracleSpec κ'}
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (p q : κ → Prop) [DecidablePred p] [DecidablePred q]
    (target : κ' → Prop) [DecidablePred target]
    (step : ∀ query state, ((impl query).run state).IsQueryBoundP target
      ((if p query then 1 else 0) + (if q query then 1 else 0)))
    (oa : OracleComp spec α) (n m : Nat) (left : oa.IsQueryBoundP p n) (right : oa.IsQueryBoundP q m) (state : σ) :
    ((simulateQ impl oa).run state).IsQueryBoundP target (n + m) := by
  induction oa using OracleComp.inductionOn generalizing n m state with
  | pure value => simp [simulateQ_pure]
  | query_bind query next ih =>
      rw [isQueryBoundP_query_bind_iff] at left right
      rw [simulateQ_query_bind, StateT.run_bind]
      have rest : ∀ result ∈ support ((impl query).run state),
          ((simulateQ impl (next result.1)).run result.2).IsQueryBoundP target
            ((if p query then n - 1 else n) + (if q query then m - 1 else m)) :=
        fun result _ => ih result.1 _ _ (left.2 result.1) (right.2 result.1) result.2
      have leftPos := left.1
      have rightPos := right.1
      refine (isQueryBoundP_bind (step query state) rest).mono ?_
      by_cases hp : p query <;> by_cases hq : q query <;>
        simp only [hp, hq, ite_true, ite_false, not_true_eq_false, false_or] at leftPos rightPos ⊢ <;> omega

/-- One wrapper step makes at most one query of a forwarded class for each source query of that class, and a finish attempt makes one BLAKE2b query and at most one finish, paid by the finish's own classes. -/
theorem wrap_step_bound (codec : Codec Reader Response) (verify : Verifier) (target : ServerAuthSpec.Domain → Prop)
    [DecidablePred target] (p q : ServerAuthSpec.Domain → Prop) [DecidablePred p] [DecidablePred q]
    (forwarded : ∀ query, (∀ raw, query ≠ .inr (.finish raw)) → target query → p query)
    (attemptCost : ∀ raw bytes, (if target (.inr (.hash bytes)) then 1 else 0) +
      (if target (.inr (.finish raw)) then 1 else 0) ≤
        (if p (.inr (.finish raw)) then 1 else 0) + (if q (.inr (.finish raw)) then 1 else 0))
    (query : ServerAuthSpec.Domain) (pending : Option PqxdhEd25519EufCma.Phase1Candidate) :
    ((wrapImpl codec verify query).run pending).IsQueryBoundP target
      ((if p query then 1 else 0) + (if q query then 1 else 0)) := by
  have lifted : ∀ query, (∀ raw, query ≠ .inr (.finish raw)) →
      ((StateT.lift (ServerAuthSpec.query query : OracleComp ServerAuthSpec _) :
        StateT (Option PqxdhEd25519EufCma.Phase1Candidate) (OracleComp ServerAuthSpec) _).run pending).IsQueryBoundP
        target ((if p query then 1 else 0) + (if q query then 1 else 0)) := by
    intro query notFinish
    simp only [StateT.run_lift, isQueryBoundP_query_bind_iff, isQueryBoundP_pure, implies_true, and_true]
    by_cases found : target query
    · have hp := forwarded query notFinish found
      exact Or.inr (by simp only [hp, ite_true]; omega)
    · exact Or.inl found
  rcases query with coin | request
  · exact lifted (.inl coin) fun _ eq => by cases eq
  cases request with
  | accept raw => exact lifted (.inr (.accept raw)) fun _ eq => by cases eq
  | build session payload => exact lifted (.inr (.build session payload)) fun _ eq => by cases eq
  | hmac key message => exact lifted (.inr (.hmac key message)) fun _ eq => by cases eq
  | hash bytes => exact lifted (.inr (.hash bytes)) fun _ eq => by cases eq
  | reveal keyId => exact lifted (.inr (.reveal keyId)) fun _ eq => by cases eq
  | finish raw =>
      change ((wrapImpl codec verify (.inr (.finish raw))).run pending).IsQueryBoundP target _
      cases pending with
      | none => simp [wrapImpl, StateT.run]
      | some init =>
          cases hresp : responseOf codec raw with
          | none => simp [wrapImpl, StateT.run, hresp]
          | some response =>
              have cost := attemptCost raw (attemptTranscript init response)
              simp only [wrapImpl, StateT.run, hresp, isQueryBoundP_query_bind_iff]
              refine ⟨?_, fun digest => ?_⟩
              · by_cases found : target (.inr (.hash (attemptTranscript init response)))
                · exact Or.inr (by simp only [found, ite_true] at cost; omega)
                · exact Or.inl found
              · split
                · simp only [isQueryBoundP_query_bind_iff, isQueryBoundP_pure, implies_true, and_true]
                  by_cases found : target (.inr (.finish raw))
                  · refine Or.inr ?_
                    by_cases hashed : target (.inr (.hash (attemptTranscript init response))) <;>
                      simp only [found, hashed, ite_true, ite_false] at cost ⊢ <;> omega
                  · exact Or.inl found
                · trivial

/-- The wrapped adversary keeps the source budgets except BLAKE2b, where every finish attempt adds at most one query. -/
theorem wrap_budget (codec : Codec Reader Response) (verify : Verifier) (adversary : Adversary)
    (Q qH qHash qFinish : Nat) (budget : AuthBudget adversary Q qH qHash)
    (finishes : ∀ input, (adversary input).IsQueryBoundP IsFinish qFinish) :
    AuthBudget (wrap codec verify adversary) Q qH (qHash + qFinish) := by
  refine ⟨fun input => ?_, fun input => ?_, fun input => ?_⟩
  · rw [wrap, isQueryBoundP_map_iff]
    have bound := simulate_two (wrapImpl codec verify) IsAcceptQuery (fun _ => False) IsAcceptQuery
      (fun query state => wrap_step_bound codec verify IsAcceptQuery IsAcceptQuery (fun _ => False)
        (fun _ _ found => found) (fun raw bytes => by simp [IsAcceptQuery])
        query state)
      (adversary input) Q 0 (budget.accept input) (isQueryBoundP_false _) (input.phase1.bind (PqxdhServerAuthNegativeControl.publicInit codec))
    simpa using bound
  · rw [wrap, isQueryBoundP_map_iff]
    have bound := simulate_two (wrapImpl codec verify) IsRomQuery (fun _ => False) IsRomQuery
      (fun query state => wrap_step_bound codec verify IsRomQuery IsRomQuery (fun _ => False)
        (fun _ _ found => found) (fun raw bytes => by simp [IsRomQuery])
        query state)
      (adversary input) qH 0 (budget.rom input) (isQueryBoundP_false _) (input.phase1.bind (PqxdhServerAuthNegativeControl.publicInit codec))
    simpa using bound
  · rw [wrap, isQueryBoundP_map_iff]
    exact simulate_two (wrapImpl codec verify) IsHashQuery IsFinish IsHashQuery
      (fun query state => wrap_step_bound codec verify IsHashQuery IsHashQuery IsFinish
        (fun _ _ found => found) (fun raw bytes => by simp [IsHashQuery, IsFinish])
        query state)
      (adversary input) qHash qFinish (budget.hash input) (finishes input) (input.phase1.bind (PqxdhServerAuthNegativeControl.publicInit codec))

/-- The wrapped adversary forwards every coin query and makes no other. -/
theorem wrap_coins (codec : Codec Reader Response) (verify : Verifier) (adversary : Adversary) (qCoin : Nat)
    (coins : ∀ input, (adversary input).IsQueryBoundP IsAuthCoin qCoin) :
    ∀ input, (wrap codec verify adversary input).IsQueryBoundP IsAuthCoin qCoin := by
  intro input
  rw [wrap, isQueryBoundP_map_iff]
  have bound := simulate_two (wrapImpl codec verify) IsAuthCoin (fun _ => False) IsAuthCoin
    (fun query state => wrap_step_bound codec verify IsAuthCoin IsAuthCoin (fun _ => False)
      (fun _ _ found => found) (fun raw bytes => by simp [IsAuthCoin])
      query state)
    (adversary input) qCoin 0 (coins input) (isQueryBoundP_false _) (input.phase1.bind (PqxdhServerAuthNegativeControl.publicInit codec))
  simpa using bound

/-- The wrapped adversary forwards at most one finish per finish attempt. -/
theorem wrap_finish (codec : Codec Reader Response) (verify : Verifier) (adversary : Adversary) (qFinish : Nat)
    (finishes : ∀ input, (adversary input).IsQueryBoundP IsFinish qFinish) :
    ∀ input, (wrap codec verify adversary input).IsQueryBoundP IsFinish qFinish := by
  intro input
  rw [wrap, isQueryBoundP_map_iff]
  have bound := simulate_two (wrapImpl codec verify) IsFinish (fun _ => False) IsFinish
    (fun query state => wrap_step_bound codec verify IsFinish IsFinish (fun _ => False)
      (fun _ _ found => found)
      (fun raw bytes => by simp [IsFinish])
      query state)
    (adversary input) qFinish 0 (finishes input) (isQueryBoundP_false _) (input.phase1.bind (PqxdhServerAuthNegativeControl.publicInit codec))
  simpa using bound

/-- The wrapped adversary makes at most one extra query per finish attempt. -/
theorem wrap_total (codec : Codec Reader Response) (verify : Verifier) (adversary : Adversary) (qTotal qFinish : Nat)
    (total : ∀ input, (adversary input).IsTotalQueryBound qTotal)
    (finishes : ∀ input, (adversary input).IsQueryBoundP IsFinish qFinish) :
    ∀ input, (wrap codec verify adversary input).IsTotalQueryBound (qTotal + qFinish) := by
  intro input
  rw [isTotalQueryBound_iff_true, wrap, isQueryBoundP_map_iff]
  exact simulate_two (wrapImpl codec verify) (fun _ => True) IsFinish (fun _ => True)
    (fun query state => wrap_step_bound codec verify (fun _ => True) (fun _ => True) IsFinish
      (fun _ _ _ => trivial) (fun raw bytes => by simp [IsFinish])
      query state)
    (adversary input) qTotal qFinish ((isTotalQueryBound_iff_true _ _).mp (total input)) (finishes input) (input.phase1.bind (PqxdhServerAuthNegativeControl.publicInit codec))

/-! ## Bounds for the retried experiment -/

/-- The transcript-hash collision of the retried experiment: on its final BLAKE2b cache, two distinct inputs share a digest with probability at most `C(qHash + qFinish + 2·Q + 2, 2)/2^512`. Each finish attempt adds one read to the single-shot count. -/
theorem attempt_collision (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (readBack : PqxdhServerAuthNegativeControl.Phase1ReadBack codec) (verify : Verifier) (revealSeed : Bool)
    (adversary : Adversary) (Q qH qHash qFinish : Nat) (budget : AuthBudget adversary Q qH qHash)
    (finishes : ∀ input, (adversary input).IsQueryBoundP IsFinish qFinish) :
    Pr{let result ← attemptGameState setup codec checks verify revealSeed adversary}[
        CacheHasCollision result.2.2.1.ctx] ≤
      ((attemptReads Q qHash qFinish).choose 2 : ℝ≥0∞) / 2 ^ 512 := by
  rw [attempt_simulation setup codec checks readBack verify revealSeed adversary, attemptReads_eq]
  exact PqxdhServerAuthTranscriptCollision.gameState_bound setup codec checks revealSeed (wrap codec verify adversary)
    Q qH (qHash + qFinish) (wrap_budget codec verify adversary Q qH qHash qFinish budget finishes)

/-- The R1 Server-authentication bound with retried responses: `PqxdhDeploymentServerAuth.serverAuthBound` at the wrapped adversary with hash budget `qHash + qFinish`. -/
noncomputable def attemptBound (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (caps : KemCaps) (verify : Verifier) (adversary : Adversary) (qCoin Q qH qHash qFinish : Nat)
    (fallback : ModifiedNonceAeadForgery) (signatureFallback : PqxdhJointIdentity.Forgery) : ℝ :=
  PqxdhDeploymentServerAuth.serverAuthBound setup codec checks caps (wrap codec verify adversary) qCoin Q qH
    (qHash + qFinish) fallback signatureFallback

/-- The bound unfolded: Gap-DH, accept-collision, record, schedule and joint-signature terms as in the single-shot bound (at the wrapped adversary), and the transcript-hash term `attemptTerm Q qHash qFinish` that counts attempts. -/
theorem attemptBound_eq (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (caps : KemCaps) (verify : Verifier) (adversary : Adversary) (qCoin Q qH qHash qFinish : Nat)
    (fallback : ModifiedNonceAeadForgery) (signatureFallback : PqxdhJointIdentity.Forgery) :
    attemptBound setup codec checks caps verify adversary qCoin Q qH qHash qFinish fallback signatureFallback =
      (serverGapDhAdvantage setup.source.crypto setup.joint setup.secretOfSeed setup.wiring
        (PqxdhJointGapDh.extractor (scanClient setup codec checks (wrap codec verify adversary) qH))).toReal +
      (Q.choose 2 : ℝ) * 64 / (2 ^ 256 : ℝ) +
      ∑ j : Fin (Q + 1), (PqxdhServerAuthPublicationLoss.recordLoss setup codec checks (wrap codec verify adversary)
        Q j fallback (entryReductionBudget caps qCoin Q (qHash + qFinish) qH + 76) +
        PqxdhServerAuthObservedSchedule.scheduleLoss setup codec checks (wrap codec verify adversary) false Q j
          (PqxdhServerAuthSessionRecord.observers codec Q j)) +
      (PqxdhJointIdentity.advantage setup.joint
        (PqxdhServerAuthJointIdentityEuf.reduction setup codec checks (wrap codec verify adversary)
          signatureFallback)).toReal +
      attemptTerm Q qHash qFinish :=
  rfl

/-- Server authentication with retried responses. In the production-order R1 game run by the wrapped adversary, the session or decoded-record failure, or a collision of the final BLAKE2b cache, has probability at most `attemptBound`; every reduction in that bound has its bill at hash budget `qHash + qFinish`, total budget `qTotal + qFinish` and finish budget `qFinish`; and, under the Phase 1 read-back contract, the experiment of that game is exactly the retried experiment run by the adversary. -/
theorem attempt_authentication_with_resources (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (checks : Checks) (caps : KemCaps) (bounded : KemBound setup caps) (verify : Verifier) (adversary : Adversary)
    (qCoin Q qH qHash qFinish qTotal : Nat) (budget : AuthBudget adversary Q qH qHash)
    (coins : ∀ input, (adversary input).IsQueryBoundP IsAuthCoin qCoin)
    (finishes : ∀ input, (adversary input).IsQueryBoundP IsFinish qFinish)
    (totalBound : ∀ input, (adversary input).IsTotalQueryBound qTotal)
    (readBack : PqxdhServerAuthNegativeControl.Phase1ReadBack codec)
    (law : X25519ClassLaw setup.source.crypto) (spread : X25519ScalarSpread setup.source.crypto)
    (correct : SourceFullCorrect setup.source setup.hmac)
    (adapter : HasAttachedVerificationAdapter
      (fun identity => setup.source.crypto.verify identity.toList) setup.joint.verify)
    (writable : PqxdhFirstBeaconRecordCanonical.ReadWritable codec.frameWrite codec.frameRead)
    (responseBack : PqxdhServerAuthNegativeControl.Phase2ReadBack codec)
    (frameBack : PqxdhServerAuthNegativeControl.FrameReadBack codec)
    (fallback : ModifiedNonceAeadForgery) (signatureFallback : PqxdhJointIdentity.Forgery) :
    (𝒟[PqxdhServerAuthCommonProbability.collisionDecision setup codec checks <$>
      PqxdhServerAuthRootObserved.orderedGame setup codec checks false (wrap codec verify adversary)] {true}).toReal ≤
      attemptBound setup codec checks caps verify adversary qCoin Q qH qHash qFinish fallback signatureFallback ∧
    PqxdhServerAuthCommonAuthentication.ReductionBills setup codec checks caps (wrap codec verify adversary) qCoin Q qH
      (qHash + qFinish) (qTotal + qFinish) qFinish fallback signatureFallback ∧
    attemptGameState setup codec checks verify false adversary =
      gameState setup codec checks false (wrap codec verify adversary) := by
  obtain ⟨bound, bills⟩ := PqxdhServerAuthCommonAuthentication.collision_authentication_with_resources setup codec checks
    caps bounded (wrap codec verify adversary) qCoin Q qH (qHash + qFinish)
    (wrap_budget codec verify adversary Q qH qHash qFinish budget finishes)
    (wrap_coins codec verify adversary qCoin coins) law spread correct adapter writable responseBack frameBack
    (qTotal + qFinish) qFinish (wrap_total codec verify adversary qTotal qFinish totalBound finishes)
    (wrap_finish codec verify adversary qFinish finishes) fallback signatureFallback
  exact ⟨bound, bills, attempt_simulation setup codec checks readBack verify false adversary⟩

end BeaconcryptCore.Computational.PqxdhServerAuthAttemptBound

/-! ## Checked theorem dependencies -/

/-- info: 'BeaconcryptCore.Computational.PqxdhServerAuthAttemptBound.attempt_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhServerAuthAttemptBound.attempt_collision

/-- info: 'BeaconcryptCore.Computational.PqxdhServerAuthAttemptBound.attempt_authentication_with_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhServerAuthAttemptBound.attempt_authentication_with_resources
