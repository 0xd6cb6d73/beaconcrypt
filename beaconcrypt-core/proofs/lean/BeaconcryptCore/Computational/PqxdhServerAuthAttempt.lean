-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.PqxdhServerAuthTranscriptCache

/-!
# Server authentication with retried registration responses

Since the registration-retry change (`beaconcrypt-core/src/registration.rs`, `RejectedResponse`, and `beaconcrypt/src/beacon.rs`, `finish_registration`), the Beacon's `finish_registration` no longer consumes its pending registration on every failure. Every failure before the pinned Server ML-DSA-65 signature verifies (a missing or malformed packet, wrong field widths, a failed transcript hash, a bad signature) returns the intact pending registration, and the Beacon accepts another candidate response with the same keys. Nothing secret-dependent runs before verification. After verification every failure (AD hash, decapsulation, DH, root, KDF, commitment, AEAD, sequence, key ID) still aborts, so at most one response per pending Beacon passes verification and decapsulation, DH and root derivation run at most once.

This module models that behaviour on top of the single-shot experiment `PqxdhServerAuthExperiment.gameState`, whose finish (`PqxdhServerAuthExperiment.finishOracle`) is now the finish of an attempt that already passed the pre-verification checks.

- `attemptOracle` is the Beacon's retried finish. In the InitSent phase with the retained Phase 1 bundle it decodes the response fields (`responseOf`); an undecodable response is rejected with nothing changed. Otherwise it hashes the registration transcript with the shared BLAKE2b oracle, exactly as the single-shot finish does, and evaluates the verification gate `verify raw digest`. A rejected attempt answers nothing and changes only the BLAKE2b cache; an accepted one runs the single-shot finish (`finishOracle`), whose transcript read is then a cache hit, so its outcome is exactly the old finish at the hashed state. In every other phase the attempt answers nothing.
- The gate `verify : Verifier` stands for the pinned Server's ML-DSA-65 verification of the candidate response. It is a public predicate of the response bytes and the transcript digest and is universally quantified without laws: route R1 does not use the security of ML-DSA, so every result holds for every gate, including one the adversary controls. As in the single-shot model, one transcript digest stands for both of the Rust's pre-verification response hash and its post-verification AD hash.
- `attemptHandler`, `attemptBody` and `attemptGameState` are the experiment with the retried finish.
- `wrapImpl` and `wrap`: an adversary-side wrapper that turns every retried finish into one BLAKE2b query on the transcript of the published Phase 1 bundle (read back with `PqxdhServerAuthNegativeControl.publicInit`), the gate, and, only for an attempt that passes it, the single-shot finish. `attempt_simulation` shows, under the approved Phase 1 read-back contract, that the retried experiment run by an adversary is exactly the single-shot experiment run by its wrapper, final states included. The wrapper makes one extra BLAKE2b query per attempt and forwards at most one finish per attempt, so every bound of the single-shot experiment applies to the retried one with the hash budget raised by the number of attempts (`PqxdhServerAuthAttemptBound`).
- `attempt_step`, `attempt_hashed`, `attempt_undecoded`, `attempt_inactive`, `attempt_rejected_kept` and `attempt_single_shot` state the retry semantics: a rejected attempt answers nothing and changes only the BLAKE2b cache, so the Beacon stays pending with the same keys; an attempt that passes the gate runs the single-shot finish, which always closes the Beacon (`finish_step`); after the first attempt that leaves the InitSent phase, no further attempt is accepted.

No assumption is used. The simulation uses the Phase 1 read-back contract `PqxdhServerAuthNegativeControl.Phase1ReadBack`, an existing approved codec contract.
-/

open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true

namespace BeaconcryptCore.Computational.PqxdhServerAuthAttempt
open PqxdhJointIdentity PqxdhServerAuthExperiment
open PqxdhJointDhExtractRoot (RootSpec)
open PqxdhJointGapDh (PublicChallenge ScalarBytes)
open PqxdhEd25519EufCma (Phase1Candidate)

variable {ι : Type} {baseSpec : OracleSpec ι} {KemSK Reader Response : Type}

/-! ## The retried finish -/

/-- The pre-verification gate: the pinned Server's ML-DSA-65 verification of a candidate response, as a public predicate of the response bytes and the transcript digest. No law is assumed. -/
abbrev Verifier := Pqxdh.Bytes → CtxRomAuth.CtxDigest → Bool

/-- The registration transcript that the Beacon hashes for a decoded response: its retained Phase 1 bundle followed by the four response fields. -/
def attemptTranscript (init : Phase1Candidate) (response : Pqxdh.SessionTranscript.ResponseFields) : Pqxdh.Bytes :=
  PqxdhTranscriptAd.transcript (PqxdhTranscriptAd.initOf init) response

/-- The Beacon's retried finish (`beacon.rs` `finish_registration`, core `registration.rs` `begin_response_authentication`, `ResponseHash::resume`, `ResponseMldsaVerification::resume`). In the InitSent phase with its retained bundle, an undecodable response is rejected with nothing changed. A decodable one is hashed with the shared BLAKE2b oracle; if the gate rejects the digest, the attempt answers nothing and only the cache has changed, so the pending Beacon keeps its keys and accepts another response. If the gate accepts, the single-shot finish `finishOracle` runs (its transcript read is a cache hit), and every later failure aborts. In every other phase the attempt answers nothing. -/
noncomputable def attemptOracle (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (verify : Verifier)
    (publicValue : PublicChallenge) (beaconSeed : IdentitySeed) (raw : Pqxdh.Bytes) :
    Game KemSK (Option Pqxdh.Bytes) := do
  let state ← get
  match state.beacon.beacon.phase with
  | .initSent _ _ _ _ =>
    match state.beaconInit, responseOf codec raw with
    | some init, some response => do
        let digest ← hashOracle (attemptTranscript init response)
        if verify raw digest then finishOracle setup codec publicValue beaconSeed raw else pure none
    | _, _ => pure none
  | _ => pure none

/-- The experiment handler with the retried finish; every other query is answered by `authHandler`. -/
noncomputable def attemptHandler (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (verify : Verifier) (publicValue : PublicChallenge) (beaconSeed : IdentitySeed) :
    QueryImpl ServerAuthSpec (Game KemSK)
  | .inl coin => forwardFamily (.inl coin)
  | .inr (.accept raw) => acceptOracle setup codec checks publicValue raw
  | .inr (.build session payload) => buildOracle setup codec checks session payload
  | .inr (.finish raw) => attemptOracle setup codec verify publicValue beaconSeed raw
  | .inr (.hmac key message) => hmacOracle key message
  | .inr (.hash bytes) => hashOracle bytes
  | .inr (.reveal keyId) => fun state => pure (revealKernel keyId state, state)

/-- The experiment body with the retried finish: the same sampling and Phase 1 as `body`, then the adversary against `attemptHandler`. -/
noncomputable def attemptBody (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (verify : Verifier) (adversary : Adversary) (revealed : Option IdentitySeed) (publicValue : PublicChallenge) :
    OracleComp RootSpec (GameState KemSK) := do
  let beaconSeed ← familyCoins sampleSeed
  let oneTime ← familyCoins PqxdhJointGapDh.sampleScalar
  let keys ← familyCoins (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen)
  let published ← familyCoins (phase1Logged setup codec beaconSeed publicValue oneTime keys.1 keys.2)
  let input : AuthInput := ⟨publicValue.identity, setup.serverKeyId, published.1.1, revealed⟩
  Prod.snd <$> (simulateQ (attemptHandler setup codec checks verify publicValue beaconSeed) (adversary input)).run
    (initialGameState setup publicValue published.1.2 published.2)

/-- The full experiment with the retried finish, sampled exactly as `gameState`. -/
noncomputable def attemptGameState (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (verify : Verifier) (revealSeed : Bool) (adversary : Adversary) :
    ProbComp (IdentitySeed × ScalarBytes × GameState KemSK × PqxdhJointDhExtractFamily.State) := do
  let seed ← sampleSeed
  let scalar ← PqxdhJointGapDh.sampleScalar
  let publicValue := PqxdhJointGapDh.challenge setup.joint setup.dh seed scalar
  let result ← (simulateQ (PqxdhExtractRomFamily.romImpl setup.hmac setup.joint setup.dh seed scalar ∘ₛ
      PqxdhJointDhExtractRoot.reduction)
    (attemptBody setup codec checks verify adversary (if revealSeed then some seed else none) publicValue)).run
      PqxdhJointDhExtractFamily.empty
  pure (seed, scalar, result.1, result.2)

/-! ## Retry semantics -/

section Steps
variable {setup : Setup baseSpec KemSK} {publicValue : PublicChallenge}

/-- Outside the InitSent phase an attempt answers nothing and changes nothing. -/
theorem attempt_inactive (codec : Codec Reader Response) (verify : Verifier) (beaconSeed : IdentitySeed)
    (raw : Pqxdh.Bytes) (state : GameState KemSK) (inactive : ¬ InitSent state) :
    (attemptOracle setup codec verify publicValue beaconSeed raw).run state = pure (none, state) := by
  simp only [attemptOracle, StateT.run_bind, StateT.run_get, pure_bind]
  cases phase : state.beacon.beacon.phase with
  | initSent control prekey oneTime kem => exact absurd ⟨control, prekey, oneTime, kem, phase⟩ inactive
  | fresh => rfl
  | freshWithCoins => rfl
  | established => rfl
  | aborted => rfl

/-- An undecodable response (missing or malformed packet, wrong widths), or an InitSent Beacon without its retained bundle, is rejected with nothing changed: no hash, no callback, the pending Beacon unchanged. -/
theorem attempt_undecoded (codec : Codec Reader Response) (verify : Verifier) (beaconSeed : IdentitySeed)
    (raw : Pqxdh.Bytes) (state : GameState KemSK)
    (undecoded : state.beaconInit = none ∨ responseOf codec raw = none) :
    (attemptOracle setup codec verify publicValue beaconSeed raw).run state = pure (none, state) := by
  simp only [attemptOracle, StateT.run_bind, StateT.run_get, pure_bind]
  cases phase : state.beacon.beacon.phase with
  | initSent control prekey oneTime kem =>
      rcases undecoded with missing | undecodable
      · simp only [missing, StateT.run_pure]
      · rcases hinit : state.beaconInit with _ | init <;> simp only [undecodable, StateT.run_pure]
  | fresh => rfl
  | freshWithCoins => rfl
  | established => rfl
  | aborted => rfl

/-- A decodable response to an InitSent Beacon with its retained bundle: one transcript read of the shared BLAKE2b oracle, then the gate; a rejected digest answers nothing at the hashed state, an accepted one runs the single-shot finish at the hashed state. -/
theorem attempt_hashed (codec : Codec Reader Response) (verify : Verifier) (beaconSeed : IdentitySeed)
    (raw : Pqxdh.Bytes) (state : GameState KemSK) (initSent : InitSent state) (init : Phase1Candidate)
    (retained : state.beaconInit = some init) (response : Pqxdh.SessionTranscript.ResponseFields)
    (decoded : responseOf codec raw = some response) :
    (attemptOracle setup codec verify publicValue beaconSeed raw).run state =
      (hashOracle (attemptTranscript init response)).run state >>= fun hashed =>
        if verify raw hashed.1 then (finishOracle setup codec publicValue beaconSeed raw).run hashed.2
        else pure (none, hashed.2) := by
  obtain ⟨control, prekey, oneTime, kem, phase⟩ := initSent
  simp only [attemptOracle, StateT.run_bind, StateT.run_get, pure_bind, phase, retained, decoded]
  refine bind_congr fun hashed => ?_
  split_ifs <;> rfl

/-- One retried finish keeps the invariant, only extends the logs, keeps the session counter, and either leaves the Beacon outside the InitSent phase (the attempt passed the gate and ran the single-shot finish, which closes it on every outcome) or is a rejection: it answers nothing and changes only the BLAKE2b cache. Outside the InitSent phase it changes nothing. This replaces, for the retried finish, the single-shot statement that every finish leaves the InitSent phase. -/
theorem attempt_step (codec : Codec Reader Response) (verify : Verifier) (beaconSeed : IdentitySeed)
    (raw : Pqxdh.Bytes) (state : GameState KemSK) (result : Option Pqxdh.Bytes × GameState KemSK)
    (supported : result ∈ support ((attemptOracle setup codec verify publicValue beaconSeed raw).run state)) :
    (GameInv Reader Response setup publicValue state → GameInv Reader Response setup publicValue result.2) ∧
      Grows state result.2 ∧ result.2.sessions = state.sessions ∧
      (InitSent result.2 → result.1 = none ∧ result.2 = { state with ctx := result.2.ctx }) ∧
      (¬ InitSent state → result.2 = state) := by
  have unchanged : result = (none, state) →
      (GameInv Reader Response setup publicValue state → GameInv Reader Response setup publicValue result.2) ∧
      Grows state result.2 ∧ result.2.sessions = state.sessions ∧
      (InitSent result.2 → result.1 = none ∧ result.2 = { state with ctx := result.2.ctx }) ∧
      (¬ InitSent state → result.2 = state) := by
    rintro rfl
    exact ⟨id, Grows.refl _, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  by_cases initSent : InitSent state
  · rcases Option.eq_none_or_eq_some state.beaconInit with hinit | ⟨init, hinit⟩
    · rw [attempt_undecoded codec verify beaconSeed raw state (Or.inl hinit), support_pure,
          Set.mem_singleton_iff] at supported
      exact unchanged supported
    · cases hresp : responseOf codec raw with
        | none =>
            rw [attempt_undecoded codec verify beaconSeed raw state (Or.inr hresp), support_pure,
              Set.mem_singleton_iff] at supported
            exact unchanged supported
        | some response =>
            rw [attempt_hashed codec verify beaconSeed raw state initSent init hinit response hresp,
              mem_support_bind_iff] at supported
            obtain ⟨hashed, hashRun, supported⟩ := supported
            obtain ⟨hashEq, hashGrown, _⟩ := hashOracle_grows _ state hashed hashRun
            have hashGrows : Grows state hashed.2 := by
              rw [hashEq]
              exact ⟨List.prefix_refl _, List.prefix_refl _, fun _ found => found, le_refl _, hashGrown⟩
            have hashInv : GameInv Reader Response setup publicValue state →
                GameInv Reader Response setup publicValue hashed.2 := fun invariant => by
              rw [hashEq]
              exact inv_ctx state _ invariant
            split at supported
            · obtain ⟨finishInv, finishGrows, finishSessions, closed, _⟩ :=
                finish_step codec beaconSeed raw hashed.2 result supported
              refine ⟨finishInv ∘ hashInv, hashGrows.trans finishGrows, ?_, fun active => absurd active closed,
                fun inactive => absurd initSent inactive⟩
              rw [finishSessions, hashEq]
            · rw [support_pure, Set.mem_singleton_iff] at supported
              subst supported
              refine ⟨hashInv, hashGrows, by rw [hashEq], fun _ => ⟨rfl, hashEq⟩, fun inactive => absurd initSent inactive⟩
  · rw [attempt_inactive codec verify beaconSeed raw state initSent, support_pure, Set.mem_singleton_iff] at supported
    exact unchanged supported

/-- A rejected attempt keeps the pending Beacon: whenever the Beacon is still in the InitSent phase after an attempt, its whole Beacon state and retained bundle are those before the attempt, so the next candidate response is processed with the same keys. -/
theorem attempt_rejected_kept (codec : Codec Reader Response) (verify : Verifier) (beaconSeed : IdentitySeed)
    (raw : Pqxdh.Bytes) (state : GameState KemSK) (result : Option Pqxdh.Bytes × GameState KemSK)
    (supported : result ∈ support ((attemptOracle setup codec verify publicValue beaconSeed raw).run state))
    (pending : InitSent result.2) :
    result.1 = none ∧ result.2.beacon = state.beacon ∧ result.2.beaconInit = state.beaconInit := by
  obtain ⟨_, _, _, rejected, _⟩ := attempt_step (Reader := Reader) (Response := Response) codec verify beaconSeed raw
    state result supported
  obtain ⟨reply, same⟩ := rejected pending
  refine ⟨reply, ?_, ?_⟩ <;> rw [same]

/-- Every step of the retried handler keeps the invariant and only extends the logs; a step outside the InitSent phase stays outside it, and only an attempt changes the Beacon. -/
theorem attemptHandler_step (codec : Codec Reader Response) (checks : Checks) (verify : Verifier)
    (beaconSeed : IdentitySeed) (query : ServerAuthSpec.Domain) (state : GameState KemSK)
    (result : ServerAuthSpec.Range query × GameState KemSK)
    (supported : result ∈ support ((attemptHandler setup codec checks verify publicValue beaconSeed query).run state)) :
    (GameInv Reader Response setup publicValue state → GameInv Reader Response setup publicValue result.2) ∧
      Grows state result.2 ∧ (¬ InitSent state → ¬ InitSent result.2) ∧
      ((∀ raw, query ≠ .inr (.finish raw)) → result.2.beacon = state.beacon) := by
  rcases query with coin | request
  · have step := authHandler_step (Reader := Reader) (Response := Response) (setup := setup)
      (publicValue := publicValue) codec checks beaconSeed (.inl coin) state result supported
    exact ⟨step.1, step.2.1, step.2.2.2.1, step.2.2.2.2⟩
  cases request with
  | finish raw =>
      obtain ⟨invariant, grows, _, _, inactive⟩ := attempt_step (Reader := Reader) (Response := Response)
        codec verify beaconSeed raw state result supported
      exact ⟨invariant, grows, fun outside => by rw [inactive outside]; exact outside,
        fun notFinish => absurd rfl (notFinish raw)⟩
  | accept raw =>
      have step := authHandler_step (Reader := Reader) (Response := Response) (setup := setup)
        (publicValue := publicValue) codec checks beaconSeed (.inr (.accept raw)) state result supported
      exact ⟨step.1, step.2.1, step.2.2.2.1, step.2.2.2.2⟩
  | build session payload =>
      have step := authHandler_step (Reader := Reader) (Response := Response) (setup := setup)
        (publicValue := publicValue) codec checks beaconSeed (.inr (.build session payload)) state result supported
      exact ⟨step.1, step.2.1, step.2.2.2.1, step.2.2.2.2⟩
  | hmac key message =>
      have step := authHandler_step (Reader := Reader) (Response := Response) (setup := setup)
        (publicValue := publicValue) codec checks beaconSeed (.inr (.hmac key message)) state result supported
      exact ⟨step.1, step.2.1, step.2.2.2.1, step.2.2.2.2⟩
  | hash bytes =>
      have step := authHandler_step (Reader := Reader) (Response := Response) (setup := setup)
        (publicValue := publicValue) codec checks beaconSeed (.inr (.hash bytes)) state result supported
      exact ⟨step.1, step.2.1, step.2.2.2.1, step.2.2.2.2⟩
  | reveal keyId =>
      have step := authHandler_step (Reader := Reader) (Response := Response) (setup := setup)
        (publicValue := publicValue) codec checks beaconSeed (.inr (.reveal keyId)) state result supported
      exact ⟨step.1, step.2.1, step.2.2.2.1, step.2.2.2.2⟩

end Steps

/-- The retried finish is single-shot after verification (`beacon.rs` `finish_registration`, `registration.rs` `ResponseMldsaVerification::resume`): once an attempt has left the Beacon outside the InitSent phase, which is exactly an attempt that passed decoding and the verification gate (`attempt_step`; a rejected attempt keeps the Beacon pending, `attempt_rejected_kept`), every attempt at every state that any adversary program then reaches answers nothing and changes nothing. This restates `PqxdhServerAuthExperiment.finish_single_shot` for retried responses: before the first verified attempt the Beacon accepts any number of further attempts. -/
theorem attempt_single_shot (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (verify : Verifier) (publicValue : PublicChallenge) (beaconSeed : IdentitySeed) (raw : Pqxdh.Bytes)
    (state : GameState KemSK) (first : Option Pqxdh.Bytes × GameState KemSK)
    (supported : first ∈ support ((attemptOracle setup codec verify publicValue beaconSeed raw).run state))
    (verified : ¬ InitSent first.2)
    {α : Type} (oa : OracleComp ServerAuthSpec α) (later : α × GameState KemSK)
    (laterSupported : later ∈ support ((simulateQ (attemptHandler setup codec checks verify publicValue beaconSeed) oa).run
      first.2))
    (next : Pqxdh.Bytes) :
    (attemptOracle setup codec verify publicValue beaconSeed next).run later.2 = pure (none, later.2) := by
  have _ := supported
  have inactive : ¬ InitSent later.2 :=
    run_rel (attemptHandler setup codec checks verify publicValue beaconSeed)
      (fun before after => ¬ InitSent before → ¬ InitSent after)
      (fun _ => id) (fun _ _ _ left right => right ∘ left)
      (fun query before after member =>
        (attemptHandler_step (Reader := Reader) (Response := Response) (setup := setup) (publicValue := publicValue)
          codec checks verify beaconSeed query before after member).2.2.1)
      oa first.2 later laterSupported verified
  exact attempt_inactive codec verify beaconSeed next later.2 inactive

/-! ## The adversary-side wrapper -/

/-- The wrapper's step: a retried finish while the published bundle is still pending becomes one BLAKE2b query on the transcript of that bundle and the decoded response, the gate, and, only when the gate accepts, the single-shot finish, after which the wrapper treats the Beacon as closed. An undecodable response, or a finish after the Beacon closed or without a published bundle, is answered with nothing and no query. Every other query is forwarded unchanged. -/
noncomputable def wrapImpl (codec : Codec Reader Response) (verify : Verifier) :
    QueryImpl ServerAuthSpec (StateT (Option Phase1Candidate) (OracleComp ServerAuthSpec))
  | .inl coin => StateT.lift (ServerAuthSpec.query (.inl coin) : OracleComp ServerAuthSpec _)
  | .inr (.accept raw) => StateT.lift (ServerAuthSpec.query (.inr (.accept raw)) : OracleComp ServerAuthSpec _)
  | .inr (.build session payload) =>
      StateT.lift (ServerAuthSpec.query (.inr (.build session payload)) : OracleComp ServerAuthSpec _)
  | .inr (.finish raw) => fun pending =>
      match pending, responseOf codec raw with
      | some init, some response => do
          let digest ← (ServerAuthSpec.query (.inr (.hash (attemptTranscript init response))) :
            OracleComp ServerAuthSpec CtxRomAuth.CtxDigest)
          if verify raw digest then do
            let reply ← (ServerAuthSpec.query (.inr (.finish raw)) : OracleComp ServerAuthSpec (Option Pqxdh.Bytes))
            pure (reply, none)
          else pure (none, some init)
      | _, _ => pure (none, pending)
  | .inr (.hmac key message) =>
      StateT.lift (ServerAuthSpec.query (.inr (.hmac key message)) : OracleComp ServerAuthSpec _)
  | .inr (.hash bytes) => StateT.lift (ServerAuthSpec.query (.inr (.hash bytes)) : OracleComp ServerAuthSpec _)
  | .inr (.reveal keyId) => StateT.lift (ServerAuthSpec.query (.inr (.reveal keyId)) : OracleComp ServerAuthSpec _)

/-- The wrapped adversary: the adversary run under `wrapImpl`, starting from the bundle that the published Phase 1 bytes read back to. -/
noncomputable def wrap (codec : Codec Reader Response) (verify : Verifier) (adversary : Adversary) : Adversary :=
  fun input => Prod.fst <$> (simulateQ (wrapImpl codec verify) (adversary input)).run
    (input.phase1.bind (PqxdhServerAuthNegativeControl.publicInit codec))

/-- A finish with no pending bundle is answered with nothing and no query. -/
theorem wrap_none (codec : Codec Reader Response) (verify : Verifier) (raw : Pqxdh.Bytes) :
    (wrapImpl codec verify (.inr (.finish raw))).run none = pure (none, none) := rfl

/-- An undecodable response is answered with nothing and no query, keeping the pending bundle. -/
theorem wrap_undecoded (codec : Codec Reader Response) (verify : Verifier) (raw : Pqxdh.Bytes) (init : Phase1Candidate)
    (undecoded : responseOf codec raw = none) :
    (wrapImpl codec verify (.inr (.finish raw))).run (some init) = pure (none, some init) := by
  simp only [wrapImpl, StateT.run, undecoded]

/-- A decodable response to a pending bundle: one BLAKE2b query on the transcript, the gate, and the single-shot finish only when the gate accepts. -/
theorem wrap_hashed (codec : Codec Reader Response) (verify : Verifier) (raw : Pqxdh.Bytes) (init : Phase1Candidate)
    (response : Pqxdh.SessionTranscript.ResponseFields) (decoded : responseOf codec raw = some response) :
    (wrapImpl codec verify (.inr (.finish raw))).run (some init) = (do
      let digest ← (ServerAuthSpec.query (.inr (.hash (attemptTranscript init response))) :
        OracleComp ServerAuthSpec CtxRomAuth.CtxDigest)
      if verify raw digest then do
        let reply ← (ServerAuthSpec.query (.inr (.finish raw)) : OracleComp ServerAuthSpec (Option Pqxdh.Bytes))
        pure (reply, none)
      else pure (none, some init)) := by
  simp only [wrapImpl, StateT.run, decoded]

/-- The wrapper's view of the Beacon: a pending bundle means the Beacon is in the InitSent phase with exactly that bundle retained; no pending bundle means it is outside the InitSent phase. -/
abbrev Pending (pending : Option Phase1Candidate) (state : GameState KemSK) : Prop :=
  match pending with
  | some init => InitSent state ∧ state.beaconInit = some init
  | none => ¬ InitSent state

/-- The single-shot finish leaves the wrapper's closed view correct on every outcome. -/
theorem finish_pending (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (publicValue : PublicChallenge) (beaconSeed : IdentitySeed) (raw : Pqxdh.Bytes) (state : GameState KemSK)
    (result : Option Pqxdh.Bytes × GameState KemSK)
    (supported : result ∈ support ((finishOracle setup codec publicValue beaconSeed raw).run state)) :
    Pending none result.2 :=
  (finish_step (Reader := Reader) (Response := Response) (setup := setup) (publicValue := publicValue) codec
    beaconSeed raw state result supported).2.2.2.1

/-- A forwarded query under the single-shot handler, read through the wrapper, is the retried handler's answer with the wrapper's state unchanged. -/
theorem lift_step {β : Type} (impl : QueryImpl ServerAuthSpec (Game KemSK)) (query : ServerAuthSpec.Domain)
    (pending : Option Phase1Candidate) (state : GameState KemSK)
    (continuation : (ServerAuthSpec.Range query × Option Phase1Candidate) × GameState KemSK → OracleComp RootSpec β) :
    ((simulateQ impl ((StateT.lift (ServerAuthSpec.query query : OracleComp ServerAuthSpec _) :
        StateT (Option Phase1Candidate) (OracleComp ServerAuthSpec) _).run pending)).run state >>= continuation) =
      ((impl query).run state >>= fun result => continuation ((result.1, pending), result.2)) := by
  simp only [StateT.run_lift, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]

/-- One wrapped step under the single-shot handler is one step of the retried handler, with the wrapper's view kept correct, for any continuation that agrees on correct views. -/
theorem wrap_step {β : Type} (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (verify : Verifier) (publicValue : PublicChallenge) (beaconSeed : IdentitySeed) (query : ServerAuthSpec.Domain)
    (pending : Option Phase1Candidate) (state : GameState KemSK) (holds : Pending pending state)
    (left : (ServerAuthSpec.Range query × Option Phase1Candidate) × GameState KemSK → OracleComp RootSpec β)
    (right : ServerAuthSpec.Range query × GameState KemSK → OracleComp RootSpec β)
    (agree : ∀ reply next after, Pending next after → left ((reply, next), after) = right (reply, after)) :
    ((simulateQ (authHandler setup codec checks publicValue beaconSeed) ((wrapImpl codec verify query).run pending)).run
        state >>= left) =
      ((attemptHandler setup codec checks verify publicValue beaconSeed query).run state >>= right) := by
  have kept : ∀ (query : ServerAuthSpec.Domain), (∀ raw, query ≠ .inr (.finish raw)) →
      ∀ result ∈ support ((authHandler setup codec checks publicValue beaconSeed query).run state),
        Pending pending result.2 := by
    intro query notFinish result member
    have beacon := (authHandler_step (Reader := Reader) (Response := Response) (setup := setup)
      (publicValue := publicValue) codec checks beaconSeed query state result member).2.2.2.2 notFinish
    have retained := PqxdhServerAuthTranscriptCache.step_beaconInit setup codec checks publicValue beaconSeed query
      state result member
    have sameInit : InitSent result.2 ↔ InitSent state := by
      simp only [InitSent, beacon]
    cases pending with
    | none => exact fun active => holds (sameInit.mp active)
    | some init => exact ⟨sameInit.mpr holds.1, retained.trans holds.2⟩
  have forwarded : (∀ raw, query ≠ .inr (.finish raw)) →
      wrapImpl codec verify query =
        StateT.lift (ServerAuthSpec.query query : OracleComp ServerAuthSpec _) →
      attemptHandler setup codec checks verify publicValue beaconSeed query =
        authHandler setup codec checks publicValue beaconSeed query →
      ((simulateQ (authHandler setup codec checks publicValue beaconSeed) ((wrapImpl codec verify query).run pending)).run
          state >>= left) =
        ((attemptHandler setup codec checks verify publicValue beaconSeed query).run state >>= right) := by
    intro notFinish wrapEq handlerEq
    rw [wrapEq, handlerEq, lift_step]
    exact bind_congr_of_forall_mem_support _ fun result member =>
      agree result.1 pending result.2 (kept query notFinish result member)
  rcases query with coin | request
  · exact forwarded (fun _ eq => by cases eq) rfl rfl
  cases request with
  | accept raw => exact forwarded (fun _ eq => by cases eq) rfl rfl
  | build session payload => exact forwarded (fun _ eq => by cases eq) rfl rfl
  | hmac key message => exact forwarded (fun _ eq => by cases eq) rfl rfl
  | hash bytes => exact forwarded (fun _ eq => by cases eq) rfl rfl
  | reveal keyId => exact forwarded (fun _ eq => by cases eq) rfl rfl
  | finish raw =>
      change ((simulateQ (authHandler setup codec checks publicValue beaconSeed)
          ((wrapImpl codec verify (.inr (.finish raw))).run pending)).run state >>= left) =
        ((attemptOracle setup codec verify publicValue beaconSeed raw).run state >>= right)
      cases pending with
      | none =>
          rw [attempt_inactive codec verify beaconSeed raw state holds, wrap_none]
          simp only [simulateQ_pure, StateT.run_pure, pure_bind]
          exact agree none none state holds
      | some init =>
          obtain ⟨initSent, retained⟩ := holds
          cases hresp : responseOf codec raw with
          | none =>
              rw [attempt_undecoded codec verify beaconSeed raw state (Or.inr hresp),
                wrap_undecoded codec verify raw init hresp]
              simp only [simulateQ_pure, StateT.run_pure, pure_bind]
              exact agree none (some init) state ⟨initSent, retained⟩
          | some response =>
              rw [attempt_hashed codec verify beaconSeed raw state initSent init retained response hresp, bind_assoc,
                wrap_hashed codec verify raw init response hresp]
              simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
                OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc]
              change ((hashOracle (attemptTranscript init response)).run state >>= _) = _
              refine bind_congr_of_forall_mem_support _ fun hashed member => ?_
              obtain ⟨hashEq, _, _⟩ := hashOracle_grows _ state hashed member
              by_cases gate : verify raw hashed.1 = true
              · simp only [gate, ↓reduceIte, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
                  OracleQuery.cont_query, id_map, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc,
                  pure_bind]
                change ((finishOracle setup codec publicValue beaconSeed raw).run hashed.2 >>= _) = _
                exact bind_congr_of_forall_mem_support _ fun result finished =>
                  agree result.1 none result.2
                    (finish_pending (Reader := Reader) setup codec publicValue beaconSeed raw hashed.2 result finished)
              · simp only [gate]
                refine agree none (some init) hashed.2 ⟨?_, ?_⟩
                · rw [hashEq]
                  exact initSent
                · rw [hashEq]
                  exact retained

/-- A whole adversary program under the wrapper and the single-shot handler is the same program under the retried handler, from every state on which the wrapper's view is correct. -/
theorem wrap_run (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (verify : Verifier) (publicValue : PublicChallenge) (beaconSeed : IdentitySeed) {α : Type}
    (oa : OracleComp ServerAuthSpec α) (pending : Option Phase1Candidate) (state : GameState KemSK)
    (holds : Pending pending state) :
    (fun result => (result.1.1, result.2)) <$>
        (simulateQ (authHandler setup codec checks publicValue beaconSeed)
          ((simulateQ (wrapImpl codec verify) oa).run pending)).run state =
      (simulateQ (attemptHandler setup codec checks verify publicValue beaconSeed) oa).run state := by
  induction oa using OracleComp.inductionOn generalizing pending state with
  | pure value => simp
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind, map_bind]
      exact wrap_step setup codec checks verify publicValue beaconSeed query pending state holds _ _
        fun reply after final correct => ih reply after final correct

/-- The initial state of a Phase 1 run makes the wrapper's view, read back from the published bytes, correct. -/
theorem initial_pending (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (readBack : PqxdhServerAuthNegativeControl.Phase1ReadBack codec) (beaconSeed : IdentitySeed)
    (publicValue : PublicChallenge) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (kemPk : PqxdhKemIndCca.MlKem768PublicKey) (kemSk : KemSK)
    (published : (Option Pqxdh.Bytes × RawCtxBeaconLifecycle.State Unit (Unit ⊕ PqxdhJointGapDh.ScalarBytes) KemSK) ×
      Option Phase1Candidate)
    (supported : published ∈ support (phase1Logged setup codec beaconSeed publicValue oneTime kemPk kemSk)) :
    Pending (published.1.1.bind (PqxdhServerAuthNegativeControl.publicInit codec))
      (initialGameState setup publicValue published.1.2 published.2) := by
  rw [phase1Logged_eq, support_pure, Set.mem_singleton_iff] at supported
  subst supported
  cases written : codec.write1 (phase1Bundle setup publicValue beaconSeed oneTime kemPk) with
  | none => simp [Pending, InitSent, initialGameState, freshBeacon]
  | some bytes =>
      simp only [Option.bind_some, PqxdhServerAuthNegativeControl.publicInit_honest codec readBack _ bytes written,
        Pending, InitSent, initialGameState]
      exact ⟨⟨_, _, _, _, rfl⟩, by trivial⟩

/-- The body with the retried finish is the single-shot body run by the wrapped adversary, under the Phase 1 read-back contract. -/
theorem body_wrap (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (readBack : PqxdhServerAuthNegativeControl.Phase1ReadBack codec) (verify : Verifier) (adversary : Adversary)
    (revealed : Option IdentitySeed) (publicValue : PublicChallenge) :
    body setup codec checks (wrap codec verify adversary) revealed publicValue =
      attemptBody setup codec checks verify adversary revealed publicValue := by
  unfold body attemptBody
  refine bind_congr fun beaconSeed => bind_congr fun oneTime => bind_congr fun keys =>
    bind_congr_of_forall_mem_support _ fun published member => ?_
  have holds := initial_pending setup codec readBack beaconSeed publicValue oneTime keys.1 keys.2 published
    (coins_support _ published member)
  dsimp only
  rw [← wrap_run setup codec checks verify publicValue beaconSeed _ _ _ holds]
  simp only [wrap, simulateQ_map, StateT.run_map, Functor.map_map]

/-- The retried experiment run by an adversary is exactly the single-shot experiment run by its wrapper, final states included, under the Phase 1 read-back contract. -/
theorem attempt_simulation (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (readBack : PqxdhServerAuthNegativeControl.Phase1ReadBack codec) (verify : Verifier) (revealSeed : Bool)
    (adversary : Adversary) :
    attemptGameState setup codec checks verify revealSeed adversary =
      gameState setup codec checks revealSeed (wrap codec verify adversary) := by
  simp only [attemptGameState, gameState, body_wrap setup codec checks readBack verify adversary]

end BeaconcryptCore.Computational.PqxdhServerAuthAttempt

/-! ## Checked theorem dependencies -/

/-- info: 'BeaconcryptCore.Computational.PqxdhServerAuthAttempt.attempt_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhServerAuthAttempt.attempt_step

/-- info: 'BeaconcryptCore.Computational.PqxdhServerAuthAttempt.attempt_rejected_kept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhServerAuthAttempt.attempt_rejected_kept

/-- info: 'BeaconcryptCore.Computational.PqxdhServerAuthAttempt.attempt_single_shot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhServerAuthAttempt.attempt_single_shot

/-- info: 'BeaconcryptCore.Computational.PqxdhServerAuthAttempt.attempt_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhServerAuthAttempt.attempt_simulation
