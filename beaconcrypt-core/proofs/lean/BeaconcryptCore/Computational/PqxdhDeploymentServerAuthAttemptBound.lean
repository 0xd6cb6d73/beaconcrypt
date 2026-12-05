-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.PqxdhDeploymentServerAuthAttempt
import BeaconcryptCore.Computational.PqxdhDeploymentHeadlineGap
import BeaconcryptCore.Computational.PqxdhServerAuthAttemptBound

/-!
# Theorem CE-A1 with retried registration finishes

This module derives Theorem CE-A1 for the deployment experiment with the retried finish (`PqxdhDeploymentServerAuthAttempt.attemptGame`) from the existing CE-A1 at the transported deployment budget (`PqxdhDeploymentServerAuthBills.ce_a1_billed`), through the exact simulation `PqxdhDeploymentServerAuthAttempt.attempt_simulation`. No existing CE-A1 statement is restated.

- `attemptBudget budget` is the deployment budget with the BLAKE2b cap raised by the finish cap `budget.finish`, the existing per-class cap on finish attempts (every attempt, rejected ones included, counts against it). `wrap_respects`: the wrapper of an adversary that respects `budget` respects `attemptBudget budget`, because it forwards every query once in its own class and turns each finish attempt into at most one BLAKE2b query and at most one finish.
- `hashCap_attempt`: the BLAKE2b cap of every reduction `R_c` grows by exactly `budget.finish`; the coin, random-oracle HMAC, accept and finish caps and the creation count are those of `budget`.
- `attempt_ce_a1_billed`: in the retried experiment, the probability of CE-A1's event (`PqxdhDeploymentServerAuth.A1NoPinnedMatch`, evaluated on the retried experiment's own transcript, where a rejected attempt appears only as its transcript-hash query) is at most the sum over the `qCreate` creation indices of the Server-authentication bound of `R_c` of the wrapped adversary at hash budget `hashCap budget + budget.finish`, with every reduction's bills. In that bound (`PqxdhDeploymentServerAuth.serverAuthBound_eq`) the hash budget enters only the transcript-hash collision term, which becomes `C(hashCap budget + budget.finish + 2·qAccept + 2, 2)/2^512`, one more transcript read per finish attempt, and the uniform-coin budget of the record reductions (`entryReductionBudget`), which counts the fresh digests that rejected attempts draw. The Gap-DH, accept-collision, record, schedule and joint-signature terms keep their multiplicities: at most one attempt per owner passes the gate, so each owner's decapsulation, DH and root derivation still run at most once.
- `attemptA1Term_eq`: that sum is `PqxdhDeploymentHeadlineGap.a1Term` (`ε_A1`) at the wrapped adversary in mode O and `attemptBudget budget`.

The premises are those of `ce_a1_billed`; the Phase 1 read-back contract, already among them, also gives the simulation. No new assumption is used.
-/

open OracleComp OracleSpec ENNReal
set_option autoImplicit false
set_option warningAsError true

namespace BeaconcryptCore.Computational.PqxdhDeploymentServerAuthAttemptBound
open PqxdhServerAuthExperiment PqxdhJointIdentity
open PqxdhServerAuthAttempt (Verifier)
open PqxdhDeploymentInterface (FullSpec ModeSpec Mode FreshBounds Budget queryClass asModeO)
open PqxdhDeploymentServerAuthAttempt (wrapImpl wrap attemptGame afterBundle)
open PqxdhDeploymentServerAuthBills (coinCap romCap hashCap totalCap)
open PqxdhServerAuthAttemptBound (simulate_two isQueryBoundP_false)
variable {ι : Type} {baseSpec : OracleSpec ι} {KemSK Reader Response X : Type}

/-! ## The attempt budget -/

/-- The deployment budget of the wrapped adversary: the BLAKE2b cap raised by the cap on finish attempts. -/
def attemptBudget (budget : Budget) : Budget := { budget with hash := budget.hash + budget.finish }

/-- The attempt budget raises only the BLAKE2b cap, by the finish cap. -/
theorem attemptBudget_cap (budget : Budget) (kind : Fin 14) :
    (attemptBudget budget).cap kind = budget.cap kind + if kind = 7 then budget.finish else 0 := by
  fin_cases kind <;> simp [Budget.cap, attemptBudget]

/-- The BLAKE2b cap of every `R_c` at the attempt budget: one more transcript read per finish attempt. -/
theorem hashCap_attempt (budget : Budget) : hashCap (attemptBudget budget) = hashCap budget + budget.finish := by
  simp only [hashCap, attemptBudget, Budget.sends, Budget.receives]
  omega

/-! ## Query counts of the wrapped adversary -/

/-- One wrapper step makes at most one query of a forwarded class for each source query of that class, and a finish attempt makes at most one BLAKE2b query and at most one finish, paid by the finish's own classes. -/
theorem wrap_step_bound (codec : Codec Reader Response) (verify : Verifier) (target : FullSpec.Domain → Prop)
    [DecidablePred target] (p q : FullSpec.Domain → Prop) [DecidablePred p] [DecidablePred q]
    (forwarded : ∀ query, (∀ index raw, query ≠ .inl (.inr (.finish index raw))) → target query → p query)
    (attemptCost : ∀ index raw bytes, (if target (.inl (.inr (.hash bytes))) then 1 else 0) +
      (if target (.inl (.inr (.finish index raw))) then 1 else 0) ≤
        (if p (.inl (.inr (.finish index raw))) then 1 else 0) + (if q (.inl (.inr (.finish index raw))) then 1 else 0))
    (query : FullSpec.Domain) (view : Nat → Option PqxdhEd25519EufCma.Phase1Candidate) :
    ((wrapImpl codec verify query).run view).IsQueryBoundP target
      ((if p query then 1 else 0) + (if q query then 1 else 0)) := by
  have lifted : ∀ query, (∀ index raw, query ≠ .inl (.inr (.finish index raw))) →
      ((StateT.lift (FullSpec.query query : OracleComp FullSpec _) :
        StateT (Nat → Option PqxdhEd25519EufCma.Phase1Candidate) (OracleComp FullSpec) _).run view).IsQueryBoundP
        target ((if p query then 1 else 0) + (if q query then 1 else 0)) := by
    intro query notFinish
    simp only [StateT.run_lift, isQueryBoundP_query_bind_iff, isQueryBoundP_pure, implies_true, and_true]
    by_cases found : target query
    · have hp := forwarded query notFinish found
      exact Or.inr (by simp only [hp, ite_true]; omega)
    · exact Or.inl found
  rcases query with (coin | command) | secrecy
  · exact lifted _ fun _ _ same => by cases same
  · cases command with
    | create pin keyId => exact lifted _ fun _ _ same => by cases same
    | accept raw => exact lifted _ fun _ _ same => by cases same
    | build session payload => exact lifted _ fun _ _ same => by cases same
    | hmac key message => exact lifted _ fun _ _ same => by cases same
    | hash bytes => exact lifted _ fun _ _ same => by cases same
    | serverSend keyId plaintext => exact lifted _ fun _ _ same => by cases same
    | serverRaw raw => exact lifted _ fun _ _ same => by cases same
    | beaconSend owner plaintext => exact lifted _ fun _ _ same => by cases same
    | beaconRaw owner raw => exact lifted _ fun _ _ same => by cases same
    | bundle index =>
        change (((FullSpec.query (.inl (.inr (.bundle index))) : OracleComp FullSpec (Option Pqxdh.Bytes)) >>= fun reply =>
          pure (reply, afterBundle codec view index reply)) : OracleComp FullSpec _).IsQueryBoundP target _
        simp only [isQueryBoundP_query_bind_iff, isQueryBoundP_pure, implies_true, and_true]
        by_cases found : target (.inl (.inr (.bundle index)))
        · have hp := forwarded _ (fun _ _ same => by cases same) found
          exact Or.inr (by simp only [hp, ite_true]; omega)
        · exact Or.inl found
    | finish index raw =>
        change ((wrapImpl codec verify (.inl (.inr (.finish index raw)))).run view).IsQueryBoundP target _
        cases hview : view index with
        | none => simp [wrapImpl, StateT.run, hview]
        | some init =>
            cases hresp : responseOf codec raw with
            | none => simp [wrapImpl, StateT.run, hview, hresp]
            | some response =>
                have cost := attemptCost index raw (PqxdhServerAuthAttempt.attemptTranscript init response)
                simp only [wrapImpl, StateT.run, hview, hresp, isQueryBoundP_query_bind_iff]
                refine ⟨?_, fun digest => ?_⟩
                · by_cases found : target (.inl (.inr (.hash (PqxdhServerAuthAttempt.attemptTranscript init response))))
                  · exact Or.inr (by simp only [found, ite_true] at cost; omega)
                  · exact Or.inl found
                · split
                  · simp only [isQueryBoundP_query_bind_iff, isQueryBoundP_pure, implies_true, and_true]
                    by_cases found : target (.inl (.inr (.finish index raw)))
                    · refine Or.inr ?_
                      by_cases hashed : target (.inl (.inr (.hash
                          (PqxdhServerAuthAttempt.attemptTranscript init response)))) <;>
                        simp only [found, hashed, ite_true, ite_false] at cost ⊢ <;> omega
                    · exact Or.inl found
                  · trivial
  · exact lifted _ fun _ _ same => by cases same

/-- The wrapper of a budget-respecting adversary respects the attempt budget: every class keeps its cap except BLAKE2b, where each finish attempt adds at most one query. -/
theorem wrap_respects (codec : Codec Reader Response) (verify : Verifier) (mode : Mode)
    (adversary : OracleComp (ModeSpec mode) X) (budget : Budget) (respects : budget.Respects adversary) :
    (attemptBudget budget).Respects (mode := .O) (wrap codec verify mode adversary) := by
  intro kind
  have source := fun kind => PqxdhDeploymentCompileSecrecy.asModeO_bound mode adversary budget respects kind
  rw [wrap, isQueryBoundP_map_iff, attemptBudget_cap]
  by_cases hash : kind = 7
  · subst hash
    simp only [ite_true]
    exact simulate_two (wrapImpl codec verify) (fun query => queryClass query = 7) (fun query => queryClass query = 5)
      (fun query => queryClass query = 7)
      (fun query view => wrap_step_bound codec verify (fun query => queryClass query = 7)
        (fun query => queryClass query = 7) (fun query => queryClass query = 5) (fun _ _ found => found)
        (fun _ _ _ => by simp [queryClass]) query view)
      (asModeO mode adversary) (budget.cap 7) (budget.cap 5) (source 7) (source 5) _
  · simp only [hash, ite_false, Nat.add_zero]
    have bound := simulate_two (wrapImpl codec verify) (fun query => queryClass query = kind) (fun _ => False)
      (fun query => queryClass query = kind)
      (fun query view => wrap_step_bound codec verify (fun query => queryClass query = kind)
        (fun query => queryClass query = kind) (fun _ => False) (fun _ _ found => found)
        (fun _ _ _ => by
          have notHash : ¬ ((7 : Fin 14) = kind) := fun same => hash same.symm
          simp [queryClass, notHash])
        query view)
      (asModeO mode adversary) (budget.cap kind) 0 (source kind) (isQueryBoundP_false _) (fun _ => none)
    simpa using bound

/-! ## CE-A1 for the retried experiment -/

/-- The CE-A1 term of the retried experiment: the sum over the `qCreate` creation indices of the Server-authentication bound of `R_c` of the wrapped adversary, at the caps of `budget` with the BLAKE2b cap raised by `budget.finish`. -/
noncomputable def attemptA1Term (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (caps : PqxdhServerAuthSourceCosts.KemCaps) (route : RawCtxServerRouting.SenderDecoder) (bounds : FreshBounds)
    (verify : Verifier) (mode : Mode) (adversary : OracleComp (ModeSpec mode) X) (budget : Budget)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) (signatureFallback : PqxdhJointIdentity.Forgery) : ℝ :=
  ∑ c : Fin budget.create, PqxdhDeploymentServerAuth.serverAuthBound setup codec checks caps
    (PqxdhDeploymentServerAuth.serverAuthAdversary setup codec route bounds .O (wrap codec verify mode adversary) c)
    (coinCap caps bounds budget) budget.accept (romCap budget) (hashCap budget + budget.finish) fallback
    signatureFallback

/-- The CE-A1 term of the retried experiment is `ε_A1` (`PqxdhDeploymentHeadlineGap.a1Term`) at the wrapped adversary in mode O and the attempt budget. -/
theorem attemptA1Term_eq (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (caps : PqxdhServerAuthSourceCosts.KemCaps) (route : RawCtxServerRouting.SenderDecoder) (bounds : FreshBounds)
    (verify : Verifier) (mode : Mode) (adversary : OracleComp (ModeSpec mode) X) (budget : Budget)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) (signatureFallback : PqxdhJointIdentity.Forgery) :
    attemptA1Term setup codec checks caps route bounds verify mode adversary budget fallback signatureFallback =
      PqxdhDeploymentHeadlineGap.a1Term setup codec checks caps route bounds .O (wrap codec verify mode adversary)
        (attemptBudget budget) fallback signatureFallback := by
  simp only [attemptA1Term, PqxdhDeploymentHeadlineGap.a1Term, hashCap_attempt]
  rfl

/-- Theorem CE-A1 with retried registration finishes, at the transported deployment budget. For an adversary that respects `budget`, the probability, in the deployment experiment with the retried finish, that some Beacon pinned to the constructed Server accepted with no session that matches it with that pin (`A1NoPinnedMatch`), on a run with `NoBundleFailure_c`, is at most `attemptA1Term`: the existing per-creation Server-authentication bound of `R_c` for the wrapped adversary, whose hash budget `hashCap budget + budget.finish` counts one transcript read per finish attempt. Every reduction's bills hold at those caps, total cap `totalCap caps bounds (attemptBudget budget)` and finish cap `budget.finish`. The event is evaluated on the retried experiment's own transcript, where a rejected attempt appears only as its transcript-hash query (`PqxdhDeploymentServerAuthAttempt.regsOf_hash`) and a verified attempt as one single-shot finish. Premises: those of `PqxdhDeploymentServerAuthBills.ce_a1_billed`. -/
theorem attempt_ce_a1_billed (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (caps : PqxdhServerAuthSourceCosts.KemCaps) (bounded : PqxdhServerAuthSourceCosts.KemBound setup caps)
    (route : RawCtxServerRouting.SenderDecoder) {A : Type}
    (ensureInit : StateT A ProbComp Bool) (identityIndex : Nat)
    (phase1 : PqxdhServerAuthNegativeControl.Phase1ReadBack codec)
    (phase2 : PqxdhServerAuthNegativeControl.Phase2ReadBack codec)
    (frameBack : PqxdhServerAuthNegativeControl.FrameReadBack codec)
    (writable : PqxdhFirstBeaconRecordCanonical.ReadWritable codec.frameWrite codec.frameRead)
    (law : PqxdhServerAuthAssumptions.X25519ClassLaw setup.source.crypto)
    (spread : PqxdhServerAuthAssumptions.X25519ScalarSpread setup.source.crypto)
    (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (adapter : PqxdhEd25519EufCma.HasAttachedVerificationAdapter
      (fun identity => setup.source.crypto.verify identity.toList) setup.joint.verify)
    (bounds : FreshBounds) (verify : Verifier) (mode : Mode) (adversary : OracleComp (ModeSpec mode) X)
    (budget : Budget) (respects : budget.Respects adversary) (runtime : A)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) (signatureFallback : PqxdhJointIdentity.Forgery) :
    (𝒟[(fun outcome => @decide (∃ c, PqxdhDeploymentServerAuth.A1NoPinnedMatch setup codec c outcome)
        (Classical.propDecidable _)) <$>
      (attemptGame setup codec checks route ensureInit identityIndex bounds verify mode adversary).run runtime]
        {true}).toReal ≤
      attemptA1Term setup codec checks caps route bounds verify mode adversary budget fallback signatureFallback ∧
    ∀ c, PqxdhServerAuthCommonAuthentication.ReductionBills setup codec checks caps
      (PqxdhDeploymentServerAuth.serverAuthAdversary setup codec route bounds .O (wrap codec verify mode adversary) c)
      (coinCap caps bounds budget) budget.accept (romCap budget) (hashCap budget + budget.finish)
      (totalCap caps bounds (attemptBudget budget)) budget.finish fallback signatureFallback := by
  have base := PqxdhDeploymentServerAuthBills.ce_a1_billed setup codec checks caps bounded route ensureInit
    identityIndex phase1 phase2 frameBack writable law spread correct adapter bounds .O (wrap codec verify mode adversary)
    (attemptBudget budget) (wrap_respects codec verify mode adversary budget respects) runtime fallback signatureFallback
  rw [hashCap_attempt] at base
  rw [PqxdhDeploymentServerAuthAttempt.attempt_simulation setup codec checks route ensureInit identityIndex bounds
    phase1 verify mode adversary]
  exact base

end BeaconcryptCore.Computational.PqxdhDeploymentServerAuthAttemptBound

/-! ## Checked theorem dependencies -/

/-- info: 'BeaconcryptCore.Computational.PqxdhDeploymentServerAuthAttemptBound.wrap_respects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhDeploymentServerAuthAttemptBound.wrap_respects

/-- info: 'BeaconcryptCore.Computational.PqxdhDeploymentServerAuthAttemptBound.attempt_ce_a1_billed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhDeploymentServerAuthAttemptBound.attempt_ce_a1_billed
