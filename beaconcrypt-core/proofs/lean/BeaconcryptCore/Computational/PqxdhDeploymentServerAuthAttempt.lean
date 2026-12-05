-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.PqxdhDeploymentEligibility
import BeaconcryptCore.Computational.PqxdhDeploymentCompileFootprint
import BeaconcryptCore.Computational.PqxdhDeploymentServerAuthEvent
import BeaconcryptCore.Computational.PqxdhRegistrationScheduleAttempt

/-!
# The common deployment experiment with retried registration finishes

Since the registration-retry change (`beaconcrypt-core/src/registration.rs`, `RejectedResponse`; `beaconcrypt/src/beacon.rs`, `finish_registration`), a Beacon rejects every response that fails before the pinned Server ML-DSA-65 signature verifies and keeps its pending registration; only a verified response runs the rest of the finish, which then always closes the Beacon. The common deployment experiment `PqxdhDeploymentSecrecy.game` and Theorem CE-A1 on it use the single-shot finish of `PqxdhRegistrationSchedule.finish`, which is now the finish of a verified attempt. This module gives the deployment experiment with the retried finish and reduces it exactly to the existing experiment against a wrapped adversary, by the method of `PqxdhServerAuthAttempt` at the R1 level.

- `pendingOf native index` is the Phase 1 bundle that a finish at owner `index` would hash: the owner's retained bundle (`PqxdhRegistrationSchedule.State.inits`) while the owner is in the InitSent phase, and nothing otherwise.
- `attemptFinish` is one retried finish in the deployment experiment. With a pending bundle and a decodable response it reads the registration transcript once from the shared BLAKE2b oracle through the deployment's `hash` command (`PqxdhServerAuthAttempt.attemptTranscript`, the transcript that `PqxdhRegistrationScheduleAttempt.ownerAttempt` hashes), evaluates the verification gate `verify : PqxdhServerAuthAttempt.Verifier` on the response bytes and the digest, and only for an accepted digest runs the deployment's single-shot `finish` command; a rejected attempt answers nothing. Without a pending bundle, or for an undecodable response, it answers nothing and changes nothing. `attemptFinish_native` shows that on the native state this is exactly the scheduler's retried finish `PqxdhRegistrationScheduleAttempt.attempt`, reply included.
- `attemptHandler` is the CE handler with that finish, and `attemptGame` is the deployment experiment with the retried finish, sampled exactly as `PqxdhDeploymentSecrecy.game`.
- The public transcript of `attemptGame` records every attempt by what it does on the public interface: a rejected attempt is recorded as its transcript-hash query and its digest, a verified attempt as that hash query followed by the single-shot finish with its reply, and an attempt with nothing to hash is not recorded. Hash entries are not registration entries (`regsOf_hash`), so CE-A1's transcript events (`PqxdhDeploymentServerAuthEvent.summarizeReg`, `accepted`, `Matched`, `A1At`, `PqxdhDeploymentServerAuth.A1NoPinnedMatch`) see exactly the verified attempts, each as one single-shot finish; a rejected attempt never appears as a failed finish, so it never marks the owner aborted in the public summary.
- `wrapImpl` and `wrap`: a deployment adversary is wrapped into a mode O adversary that tracks, from the public bundle bytes it sees (read back with `PqxdhServerAuthNegativeControl.publicInit`), the pending bundle of every owner, turns each retried finish into one `hash` query on the transcript of that bundle and the decoded response, the gate, and, only for an accepted digest, one `finish` query, after which it treats the owner as closed. `attempt_simulation` shows, under the approved Phase 1 read-back contract, that the retried experiment run by an adversary is exactly the existing experiment in mode O run by its wrapper, outcomes and final states (transcript included) equal.

No assumption is used. The simulation uses the Phase 1 read-back contract `PqxdhServerAuthNegativeControl.Phase1ReadBack`, an existing approved codec contract.
-/

open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true

namespace BeaconcryptCore.Computational.PqxdhDeploymentServerAuthAttempt
open PqxdhServerAuthExperiment PqxdhJointIdentity
open PqxdhServerAuthAttempt (Verifier attemptTranscript)
open PqxdhDeploymentInterface (Spec FullSpec ModeSpec Mode FreshBounds asModeO Entry)
open PqxdhDeploymentSecrecy (Ledger)
open PqxdhEd25519EufCma (Phase1Candidate)
open PqxdhDeploymentEligibility (phaseClass Alike)
variable {ι : Type} {baseSpec : OracleSpec ι} {KemSK Reader Response A X : Type}

/-! ## The pending bundle of an owner -/

/-- The Phase 1 bundle that a finish at owner `index` hashes: the owner's retained bundle while it is in the InitSent phase, nothing for an absent owner or an owner in any other phase. -/
def pendingOf (native : PqxdhRegistrationSchedule.State KemSK) (index : Nat) : Option Phase1Candidate :=
  match native.owners[index]? with
  | some owner => if phaseClass owner.beacon.phase = .initSent then native.inits index else none
  | none => none

/-- Two native states with the same owner views and the same retained bundles have the same pending bundles. -/
theorem pending_alike (before after : PqxdhRegistrationSchedule.State KemSK) (alike : Alike before after)
    (inits : after.inits = before.inits) : pendingOf after = pendingOf before := by
  funext index
  have same := alike.2.2 index
  unfold pendingOf
  rw [inits]
  rcases hb : before.owners[index]? with _ | b <;> rcases ha : after.owners[index]? with _ | a <;>
    rw [hb, ha] at same
  · simp at same
  · simp at same
  · have phases : phaseClass a.beacon.phase = phaseClass b.beacon.phase :=
      congrArg Prod.fst (Option.some.inj same)
    show (if phaseClass a.beacon.phase = .initSent then before.inits index else none) =
      (if phaseClass b.beacon.phase = .initSent then before.inits index else none)
    rw [phases]

/-- Appending an owner outside the InitSent phase keeps every pending bundle. -/
theorem pending_create (native : PqxdhRegistrationSchedule.State KemSK) (owner : PqxdhRegistrationSchedule.Owner KemSK)
    (fresh : phaseClass owner.beacon.phase ≠ .initSent) :
    pendingOf { native with owners := native.owners ++ [owner] } = pendingOf native := by
  funext position
  simp only [pendingOf]
  rcases Nat.lt_or_ge position native.owners.length with below | above
  · rw [List.getElem?_append_left below]
  · rw [List.getElem?_append_right above, List.getElem?_eq_none_iff.mpr above]
    cases position - native.owners.length with
    | zero => simp [fresh]
    | succ k => simp

/-! ## The retried finish in the deployment experiment -/

/-- One retried finish at owner `index` in the deployment experiment. With a pending bundle and a decodable response, the registration transcript is read once from the shared BLAKE2b oracle through the deployment's `hash` command, and the verification gate is evaluated on the response bytes and the digest; an accepted digest runs the deployment's single-shot `finish` command, a rejected one answers nothing. Without a pending bundle, or for an undecodable response, the attempt answers nothing and changes nothing. -/
noncomputable def attemptFinish (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (serverSeed : IdentitySeed) (bounds : FreshBounds)
    (verify : Verifier) (index : Nat) (raw : Pqxdh.Bytes) :
    StateT (PqxdhDeploymentSecrecy.State KemSK) ProbComp (Option Pqxdh.Bytes) := fun state =>
  match pendingOf state.2.native index, responseOf codec raw with
  | some init, some response => do
      let hashed ← (PqxdhDeploymentSecrecy.handler setup codec checks route serverSeed bounds
        (.inl (.inr (.hash (attemptTranscript init response))))).run state
      if verify raw hashed.1 then
        (PqxdhDeploymentSecrecy.handler setup codec checks route serverSeed bounds
          (.inl (.inr (.finish index raw)))).run hashed.2
      else pure (none, hashed.2)
  | _, _ => pure (none, state)

/-- The CE handler with the retried finish; every other query is answered by `PqxdhDeploymentSecrecy.handler`. -/
noncomputable def attemptHandler (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (serverSeed : IdentitySeed) (bounds : FreshBounds)
    (verify : Verifier) : QueryImpl FullSpec (StateT (PqxdhDeploymentSecrecy.State KemSK) ProbComp)
  | .inl (.inr (.finish index raw)) => attemptFinish setup codec checks route serverSeed bounds verify index raw
  | query => PqxdhDeploymentSecrecy.handler setup codec checks route serverSeed bounds query

/-- The common deployment experiment with the retried finish: the actual Server constructor with a generated seed, then the adversary (in mode O form) against `attemptHandler` from the empty ledger and the initial native state, exactly as `PqxdhDeploymentSecrecy.game`. -/
noncomputable def attemptGame (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (ensureInit : StateT A ProbComp Bool) (identityIndex : Nat)
    (bounds : FreshBounds) (verify : Verifier) (mode : Mode) (adversary : OracleComp (ModeSpec mode) X) :
    StateT A ProbComp (Option (PqxdhRegistrationJointServerBirth.ClientCreated Unit × X ×
      PqxdhDeploymentSecrecy.State KemSK)) := fun runtime => do
  let born ← (PqxdhLiveServerConstruction.construct setup.joint ensureInit identityIndex setup.serverKeyId none).run runtime
  match born.1 with
  | none => pure (none, born.2)
  | some created =>
    (fun result => (some (PqxdhRegistrationJointServerBirth.encode created, result), born.2)) <$>
      (simulateQ (attemptHandler setup codec checks route created.seed bounds verify) (asModeO mode adversary)).run
        (Ledger.empty, PqxdhDeploymentNative.initial created)

/-! ## One CE step -/

/-- One query of the CE handler runs the secrecy layer's program for it on the native handler. -/
theorem handler_run (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (serverSeed : IdentitySeed) (bounds : FreshBounds)
    (query : FullSpec.Domain) (ledger : Ledger) (state : PqxdhDeploymentNative.State KemSK) :
    (PqxdhDeploymentSecrecy.handler setup codec checks route serverSeed bounds query).run (ledger, state) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (PqxdhDeploymentNative.handler setup codec checks route serverSeed)
          ((PqxdhDeploymentSecrecy.ledgerImpl setup.source.crypto codec setup.serverKeyId bounds query).run
            ledger)).run state := rfl

/-- A command of the CE handler is the native command, recorded with its reply. -/
theorem handler_command (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (serverSeed : IdentitySeed) (bounds : FreshBounds)
    (query : Spec.Domain) (ledger : Ledger) (state : PqxdhDeploymentNative.State KemSK) :
    (PqxdhDeploymentSecrecy.handler setup codec checks route serverSeed bounds (.inl query)).run (ledger, state) =
      (fun result => (result.1, (ledger.record (.inl query) result.1, result.2))) <$>
        (PqxdhDeploymentNative.handler setup codec checks route serverSeed query).run state := by
  rw [handler_run, PqxdhDeploymentSecrecy.ledgerImpl_forward, simulateQ_map, simulateQ_spec_query, StateT.run_map,
    Functor.map_map]
  rfl

/-- A registration-scheduler step on the native state. -/
theorem onNative_run {Result : Type} (work : PqxdhRegistrationSchedule.Game KemSK Result)
    (state : PqxdhDeploymentNative.State KemSK) :
    (PqxdhDeploymentNative.onNative work).run state =
      (fun result => (result.1, { state with native := result.2 })) <$> work.run state.native := rfl

/-- Every query other than a finish is answered by the existing CE handler. -/
theorem attemptHandler_other (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (serverSeed : IdentitySeed) (bounds : FreshBounds)
    (verify : Verifier) (query : FullSpec.Domain)
    (notFinish : ∀ index raw, query ≠ .inl (.inr (.finish index raw))) :
    attemptHandler setup codec checks route serverSeed bounds verify query =
      PqxdhDeploymentSecrecy.handler setup codec checks route serverSeed bounds query := by
  rcases query with (coin | command) | secrecy
  · rfl
  · cases command with
    | finish index raw => exact absurd rfl (notFinish index raw)
    | create pin keyId => rfl
    | bundle owner => rfl
    | accept raw => rfl
    | build session payload => rfl
    | hmac key message => rfl
    | hash bytes => rfl
    | serverSend keyId plaintext => rfl
    | serverRaw raw => rfl
    | beaconSend owner plaintext => rfl
    | beaconRaw owner raw => rfl
  · rfl

/-- A retried finish without a pending bundle, or with an undecodable response, answers nothing and changes nothing. -/
theorem attemptFinish_unhashed (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (serverSeed : IdentitySeed) (bounds : FreshBounds)
    (verify : Verifier) (index : Nat) (raw : Pqxdh.Bytes) (state : PqxdhDeploymentSecrecy.State KemSK)
    (unhashed : pendingOf state.2.native index = none ∨ responseOf codec raw = none) :
    (attemptFinish setup codec checks route serverSeed bounds verify index raw).run state = pure (none, state) := by
  rcases unhashed with missing | undecodable
  · simp only [attemptFinish, StateT.run, missing]
  · simp only [attemptFinish, StateT.run, undecodable]
    cases pendingOf state.2.native index <;> rfl

/-- A retried finish with a pending bundle and a decodable response: one `hash` command on the registration transcript, then the gate, and the single-shot `finish` command only for an accepted digest. -/
theorem attemptFinish_hashed (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (serverSeed : IdentitySeed) (bounds : FreshBounds)
    (verify : Verifier) (index : Nat) (raw : Pqxdh.Bytes) (state : PqxdhDeploymentSecrecy.State KemSK)
    (init : Phase1Candidate) (response : Pqxdh.SessionTranscript.ResponseFields)
    (pending : pendingOf state.2.native index = some init) (decoded : responseOf codec raw = some response) :
    (attemptFinish setup codec checks route serverSeed bounds verify index raw).run state =
      ((PqxdhDeploymentSecrecy.handler setup codec checks route serverSeed bounds
        (.inl (.inr (.hash (attemptTranscript init response))))).run state >>= fun hashed =>
        if verify raw hashed.1 then
          (PqxdhDeploymentSecrecy.handler setup codec checks route serverSeed bounds
            (.inl (.inr (.finish index raw)))).run hashed.2
        else pure (none, hashed.2)) := by
  simp only [attemptFinish, StateT.run, pending, decoded]

/-! ## Faithfulness to the scheduler's retried finish -/

/-- On the native state, the retried finish of the deployment experiment is exactly the scheduler's retried finish `PqxdhRegistrationScheduleAttempt.attempt` (through `PqxdhDeploymentNative.onNative`), reply included: the same transcript read on the shared BLAKE2b cache, the same gate, and the single-shot owner finish only for an accepted digest. The secrecy layer only records the public commands. -/
theorem attemptFinish_native (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (serverSeed : IdentitySeed) (bounds : FreshBounds)
    (verify : Verifier) (index : Nat) (raw : Pqxdh.Bytes) (ledger : Ledger)
    (state : PqxdhDeploymentNative.State KemSK) :
    (fun result => (result.1, result.2.2)) <$>
        (attemptFinish setup codec checks route serverSeed bounds verify index raw).run (ledger, state) =
      (PqxdhDeploymentNative.onNative (PqxdhRegistrationScheduleAttempt.attempt setup codec verify index raw)).run
        state := by
  have unchanged : pendingOf state.native index = none ∨ responseOf codec raw = none →
      (attemptFinish setup codec checks route serverSeed bounds verify index raw).run (ledger, state) =
        pure (none, (ledger, state)) :=
    attemptFinish_unhashed setup codec checks route serverSeed bounds verify index raw (ledger, state)
  rw [onNative_run]
  cases found : state.native.owners[index]? with
  | none =>
      rw [unchanged (Or.inl (by simp only [pendingOf, found])),
        PqxdhRegistrationScheduleAttempt.attempt_missing setup codec verify index raw state.native found]
      simp only [map_pure]
  | some owner =>
      have kept : state.native.owners.set index owner = state.native.owners := by
        obtain ⟨bound, atIndex⟩ := List.getElem?_eq_some_iff.mp found
        rw [← atIndex, List.set_getElem_self bound]
      have attemptRun : (PqxdhRegistrationScheduleAttempt.attempt setup codec verify index raw).run state.native =
          (fun result => (result.1.1, ({ state.native with shared := result.2, owners := state.native.owners.set index result.1.2 } :
            PqxdhRegistrationSchedule.State KemSK))) <$>
          (PqxdhRegistrationScheduleAttempt.ownerAttempt setup codec verify (state.native.inits index) raw owner).run
            state.native.shared :=
        PqxdhRegistrationScheduleAttempt.attempt_source setup codec verify index raw state.native owner found
      have pureAttempt : PqxdhRegistrationScheduleAttempt.ownerAttempt setup codec verify (state.native.inits index) raw
          owner = pure (none, owner) → pendingOf state.native index = none ∨ responseOf codec raw = none →
          (fun result => (result.1, result.2.2)) <$>
            (attemptFinish setup codec checks route serverSeed bounds verify index raw).run (ledger, state) =
          (fun result => (result.1, { state with native := result.2 })) <$>
            (PqxdhRegistrationScheduleAttempt.attempt setup codec verify index raw).run state.native := by
        intro attemptPure unhashed
        rw [unchanged unhashed, attemptRun, attemptPure]
        simp only [StateT.run_pure, map_pure, kept]
      by_cases active : phaseClass owner.beacon.phase = .initSent
      · obtain ⟨control, prekey, oneTime, kem, phase⟩ : ∃ control prekey oneTime kem,
            owner.beacon.phase = .initSent control prekey oneTime kem := by
          cases phase : owner.beacon.phase with
          | initSent control prekey oneTime kem => exact ⟨control, prekey, oneTime, kem, rfl⟩
          | _ => simp [phase, phaseClass] at active
        cases hinit : state.native.inits index with
        | none =>
            exact pureAttempt (by simp only [PqxdhRegistrationScheduleAttempt.ownerAttempt, phase, hinit])
              (Or.inl (by simp only [pendingOf, found, active, ite_true, hinit]))
        | some init =>
            cases hresp : responseOf codec raw with
            | none =>
                exact pureAttempt (by simp only [PqxdhRegistrationScheduleAttempt.ownerAttempt, phase, hinit, hresp])
                  (Or.inr hresp)
            | some response =>
                have pending : pendingOf state.native index = some init := by
                  simp only [pendingOf, found, active, ite_true, hinit]
                have finishRun : ∀ native : PqxdhRegistrationSchedule.State KemSK, native.owners = state.native.owners →
                    native.inits = state.native.inits →
                    (PqxdhRegistrationSchedule.finish setup codec index raw).run native =
                      (fun result => (result.1.1, ({ native with shared := result.2, owners := native.owners.set index result.1.2 } :
                        PqxdhRegistrationSchedule.State KemSK))) <$>
                      (PqxdhRegistrationSchedule.ownerFinish setup codec (some init) raw owner).run native.shared := by
                  intro native owners inits
                  have nativeFound : native.owners[index]? = some owner := by rw [owners]; exact found
                  have retained : native.inits index = some init := by rw [inits]; exact hinit
                  have source := PqxdhRegistrationSchedule.finish_source setup codec index raw native owner nativeFound
                  rw [retained] at source
                  exact source
                rw [attemptFinish_hashed setup codec checks route serverSeed bounds verify index raw (ledger, state) init
                  response pending hresp, attemptRun]
                simp only [handler_command, PqxdhDeploymentNative.handler, onNative_run,
                  PqxdhRegistrationSchedule.handler, PqxdhRegistrationSchedule.onShared_run,
                  PqxdhRegistrationScheduleAttempt.ownerAttempt, phase, hinit, hresp, StateT.run_bind, map_bind,
                  bind_map_left]
                refine bind_congr fun hashed => ?_
                by_cases gate : verify raw hashed.1 = true
                · simp only [gate, ↓reduceIte]
                  rw [finishRun ⟨hashed.2, state.native.owners, state.native.inits⟩ rfl rfl]
                  simp only [Functor.map_map]
                · simp only [gate, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure, kept]
      · exact pureAttempt
          (by
            unfold PqxdhRegistrationScheduleAttempt.ownerAttempt
            cases phase : owner.beacon.phase with
            | initSent control prekey oneTime kem => simp [phase, phaseClass] at active
            | _ => rfl)
          (Or.inl (by simp only [pendingOf, found, active, ite_false]))

/-! ## The transcript of a rejected attempt -/

/-- A hash entry is not a registration entry: appending one keeps the registration view of a transcript, so CE-A1's transcript events do not see a rejected attempt. -/
theorem regsOf_hash (transcript : List Entry) (bytes : Pqxdh.Bytes) (digest : CtxRomAuth.CtxDigest) :
    PqxdhDeploymentServerAuthEvent.regsOf (transcript ++ [⟨.inl (.inr (.hash bytes)), digest⟩]) =
      PqxdhDeploymentServerAuthEvent.regsOf transcript := by
  simp [PqxdhDeploymentServerAuthEvent.regsOf, PqxdhDeploymentServerAuthEvent.regOfEntry]

/-! ## Pending bundles along native steps -/

/-- A Server record command keeps every pending bundle. -/
theorem serverStep_pending (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (state : PqxdhDeploymentNative.State KemSK)
    (result : RawCtxServerMixed.SourceSpec.Range query × PqxdhDeploymentNative.State KemSK)
    (supported : result ∈ support ((PqxdhDeploymentNative.serverStep setup codec route query).run state)) :
    pendingOf result.2.native = pendingOf state.native := by
  simp only [PqxdhDeploymentNative.serverStep, StateT.run, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at supported
  obtain ⟨inner, member, rfl⟩ := supported
  obtain ⟨cache, same⟩ := PqxdhDeploymentNative.record_support setup codec _ state.native inner member
  simp only [PqxdhDeploymentNative.produce, PqxdhDeploymentNative.withServer, same]
  rfl

/-- A Beacon record command keeps every pending bundle: it keeps every owner's phase class and every retained bundle. -/
theorem beaconStep_pending (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (index : Nat)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (state : PqxdhDeploymentNative.State KemSK)
    (result : RawCtxMixedOwner.SourceSpec.Range query × PqxdhDeploymentNative.State KemSK)
    (supported : result ∈ support ((PqxdhDeploymentNative.beaconStep setup codec index query).run state)) :
    pendingOf result.2.native = pendingOf state.native := by
  have alike := PqxdhDeploymentEligibility.beaconStep_alike setup codec index query state result supported
  have inits : result.2.native.inits = state.native.inits := by
    unfold PqxdhDeploymentNative.beaconStep at supported
    cases found : state.native.owners[index]? with
    | none =>
        simp only [found, StateT.run, support_pure, Set.mem_singleton_iff] at supported
        subst supported
        rfl
    | some owner =>
        simp only [found, StateT.run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
        obtain ⟨inner, member, rfl⟩ := supported
        obtain ⟨cache, same⟩ := PqxdhDeploymentNative.record_support setup codec _ state.native inner member
        simp only [PqxdhDeploymentNative.produce, same]
  exact pending_alike _ _ alike inits

/-- A registration-scheduler step on the shared state alone keeps every pending bundle. -/
theorem onShared_pending {Result : Type} (work : PqxdhServerAuthNative.NativeGame KemSK Result) (state : PqxdhDeploymentNative.State KemSK)
    (result : Result × PqxdhDeploymentNative.State KemSK)
    (supported : result ∈ support ((PqxdhDeploymentNative.onNative (PqxdhRegistrationSchedule.onShared work)).run
      state)) :
    pendingOf result.2.native = pendingOf state.native := by
  rw [onNative_run, PqxdhRegistrationSchedule.onShared_run, Functor.map_map, support_map] at supported
  obtain ⟨inner, _, rfl⟩ := supported
  rfl

/-- A native command other than a bundle or a finish keeps every pending bundle. -/
theorem native_kept (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (serverSeed : IdentitySeed) (query : Spec.Domain)
    (notBundle : ∀ index, query ≠ .inr (.bundle index)) (notFinish : ∀ index raw, query ≠ .inr (.finish index raw))
    (state : PqxdhDeploymentNative.State KemSK) (result : Spec.Range query × PqxdhDeploymentNative.State KemSK)
    (supported : result ∈ support ((PqxdhDeploymentNative.handler setup codec checks route serverSeed query).run
      state)) :
    pendingOf result.2.native = pendingOf state.native := by
  rcases query with coin | command
  · simp only [PqxdhDeploymentNative.handler, StateT.run_lift, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at supported
    obtain ⟨_, _, same⟩ := supported
    cases same
    rfl
  cases command with
  | bundle index => exact absurd rfl (notBundle index)
  | finish index raw => exact absurd rfl (notFinish index raw)
  | create pin keyId =>
      cases parsed : PqxdhDeploymentInterface.parsePin pin with
      | none =>
          simp only [PqxdhDeploymentNative.handler, parsed, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at supported
          subst supported
          rfl
      | some word =>
          simp only [PqxdhDeploymentNative.handler, parsed, StateT.run_map, onNative_run, Functor.map_map,
            support_map, Set.mem_image] at supported
          obtain ⟨inner, member, rfl⟩ := supported
          obtain ⟨seed, prekey, keys, rfl⟩ := PqxdhDeploymentEligibility.create_support setup word keyId state.native
            inner member
          exact pending_create state.native _ (by simp [phaseClass])
  | accept raw =>
      exact onShared_pending (PqxdhServerAuthNative.nativeAccept setup codec checks serverSeed
        PqxdhRegistrationSchedule.observationScalar raw) state result supported
  | build session payload =>
      exact onShared_pending (PqxdhServerAuthNative.nativeBuild setup codec checks session payload) state result supported
  | hmac key message =>
      exact onShared_pending (PqxdhServerAuthNative.nativeHmac setup serverSeed
        PqxdhRegistrationSchedule.observationScalar key message) state result supported
  | hash bytes => exact onShared_pending (PqxdhServerAuthNative.nativeHash bytes) state result supported
  | serverSend keyId plaintext =>
      exact serverStep_pending setup codec route (.inl (plaintext, keyId)) state result supported
  | serverRaw raw => exact serverStep_pending setup codec route (.inr raw) state result supported
  | beaconSend owner plaintext => exact beaconStep_pending setup codec owner (.inl plaintext) state result supported
  | beaconRaw owner raw => exact beaconStep_pending setup codec owner (.inr raw) state result supported

/-- A native program of experiment coins and sends keeps every pending bundle. -/
theorem coinSend_pending {Value : Type} (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (checks : Checks) (route : RawCtxServerRouting.SenderDecoder) (serverSeed : IdentitySeed)
    (program : OracleComp Spec Value)
    (bounded : program.IsQueryBoundP (fun query => PqxdhDeploymentSecrecy.coinOrSend query = false) 0)
    (state : PqxdhDeploymentNative.State KemSK) (result : Value × PqxdhDeploymentNative.State KemSK)
    (supported : result ∈ support ((simulateQ (PqxdhDeploymentNative.handler setup codec checks route serverSeed)
      program).run state)) :
    pendingOf result.2.native = pendingOf state.native := by
  induction program using OracleComp.inductionOn generalizing state with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst supported
      rfl
  | query_bind query next ih =>
      rw [isQueryBoundP_query_bind_iff] at bounded
      obtain ⟨allowed, rest⟩ := bounded
      have kind : PqxdhDeploymentSecrecy.coinOrSend query = true := by
        rcases allowed with free | impossible
        · simpa using free
        · omega
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨reply, middle⟩, first, second⟩ := supported
      have firstKept : pendingOf middle.native = pendingOf state.native := by
        refine native_kept setup codec checks route serverSeed query (fun index same => ?_)
          (fun index raw same => ?_) state _ first
        · subst same
          simp [PqxdhDeploymentSecrecy.coinOrSend] at kind
        · subst same
          simp [PqxdhDeploymentSecrecy.coinOrSend] at kind
      have restBound := rest reply
      simp only [kind, Bool.true_eq_false, ite_false] at restBound
      exact (ih reply restBound middle second).trans firstKept

/-- A CE query other than a bundle or a finish keeps every pending bundle. -/
theorem handler_kept (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (serverSeed : IdentitySeed) (bounds : FreshBounds)
    (query : FullSpec.Domain) (notBundle : ∀ index, query ≠ .inl (.inr (.bundle index)))
    (notFinish : ∀ index raw, query ≠ .inl (.inr (.finish index raw))) (state : PqxdhDeploymentSecrecy.State KemSK)
    (result : FullSpec.Range query × PqxdhDeploymentSecrecy.State KemSK)
    (supported : result ∈ support ((PqxdhDeploymentSecrecy.handler setup codec checks route serverSeed bounds
      query).run state)) :
    pendingOf result.2.2.native = pendingOf state.2.native := by
  rcases state with ⟨ledger, native⟩
  rcases query with command | secrecy
  · rw [handler_command, support_map] at supported
    obtain ⟨reached, member, rfl⟩ := supported
    exact native_kept setup codec checks route serverSeed command (fun index same => notBundle index (by rw [same]))
      (fun index raw same => notFinish index raw (by rw [same])) native reached member
  · rw [handler_run, support_map] at supported
    obtain ⟨reached, member, rfl⟩ := supported
    exact coinSend_pending setup codec checks route serverSeed _
      (PqxdhDeploymentSecrecy.secrecy_frame setup.source.crypto codec setup.serverKeyId bounds secrecy ledger) native
      reached member

/-- The wrapper's view after a bundle reply: a published bundle's bytes, read back, become the owner's pending bundle; a rejected bundle call changes nothing. -/
def afterBundle (codec : Codec Reader Response) (view : Nat → Option Phase1Candidate) (index : Nat) :
    Option Pqxdh.Bytes → Nat → Option Phase1Candidate
  | some bytes => Function.update view index (PqxdhServerAuthNegativeControl.publicInit codec bytes)
  | none => view

/-- A CE bundle sets the owner's pending bundle to the bundle its published bytes read back to, under the approved Phase 1 read-back contract, and changes nothing when it is rejected. -/
theorem handler_bundle (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (serverSeed : IdentitySeed) (bounds : FreshBounds)
    (readBack : PqxdhServerAuthNegativeControl.Phase1ReadBack codec) (index : Nat)
    (state : PqxdhDeploymentSecrecy.State KemSK) (result : Option Pqxdh.Bytes × PqxdhDeploymentSecrecy.State KemSK)
    (supported : result ∈ support ((PqxdhDeploymentSecrecy.handler setup codec checks route serverSeed bounds
      (.inl (.inr (.bundle index)))).run state)) :
    pendingOf result.2.2.native = afterBundle codec (pendingOf state.2.native) index result.1 := by
  rcases state with ⟨ledger, native⟩
  rw [handler_command, support_map] at supported
  obtain ⟨reached, member, rfl⟩ := supported
  change reached ∈ support ((PqxdhDeploymentNative.onNative (PqxdhRegistrationSchedule.bundle setup codec index)).run
    native) at member
  rw [onNative_run, support_map] at member
  obtain ⟨step, stepMember, rfl⟩ := member
  dsimp only
  cases found : native.native.owners[index]? with
  | none =>
      simp only [PqxdhRegistrationSchedule.bundle, StateT.run_bind, StateT.run_get, pure_bind, found, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at stepMember
      subst stepMember
      rfl
  | some owner =>
      change step ∈ support (PqxdhRegistrationSchedule.bundle setup codec index native.native) at stepMember
      rw [PqxdhRegistrationSchedule.bundle_source setup codec index native.native owner found, support_map] at stepMember
      obtain ⟨logged, loggedMember, rfl⟩ := stepMember
      have unlogged : logged.1 ∈ support (simulateQ (PqxdhRegistrationSchedule.bundleCallbacks setup codec
          owner.beacon.identity) (PqxdhLivePhase1Bundle.bundle (PqxdhRegistrationSchedule.projection setup index)
            owner)) := by
        rw [← PqxdhRegistrationSchedule.bundleLog_fst, support_map]
        exact ⟨logged, loggedMember, rfl⟩
      obtain ⟨rejected, published⟩ := PqxdhDeploymentCompileFootprint.bundle_owner setup codec index owner logged.1
        unlogged
      obtain ⟨logRejected, logPublished⟩ := PqxdhDeploymentCompileFootprint.bundle_log setup codec index owner _ logged
        loggedMember
      have bound : index < native.native.owners.length := (List.getElem?_eq_some_iff.mp found).1
      dsimp only
      rcases outcome : logged.1.1 with _ | bytes
      · have same := rejected outcome
        have logSame := logRejected outcome
        have kept : native.native.owners.set index owner = native.native.owners := by
          obtain ⟨bound, atIndex⟩ := List.getElem?_eq_some_iff.mp found
          rw [← atIndex, List.set_getElem_self bound]
        simp only [afterBundle, same, logSame, Function.update_eq_self, kept]
      · obtain ⟨fresh, prekey, oneTime, kem, candidate, _, after, _, _⟩ := published bytes outcome
        obtain ⟨stored, storedEq, storedWritten⟩ := logPublished bytes outcome
        funext position
        simp only [afterBundle]
        by_cases same : position = index
        · subst same
          simp only [pendingOf, List.getElem?_set_self bound, after, phaseClass, ite_true, Function.update_self,
            storedEq, PqxdhServerAuthNegativeControl.publicInit_honest codec readBack stored bytes storedWritten]
        · simp only [pendingOf, List.getElem?_set_ne (Ne.symm same), Function.update_of_ne same]

/-- A CE finish at an owner with a pending bundle closes that owner and keeps every other pending bundle. -/
theorem handler_finish_closes (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (serverSeed : IdentitySeed) (bounds : FreshBounds) (index : Nat)
    (raw : Pqxdh.Bytes) (state : PqxdhDeploymentSecrecy.State KemSK) (init : Phase1Candidate)
    (pending : pendingOf state.2.native index = some init)
    (result : Option Pqxdh.Bytes × PqxdhDeploymentSecrecy.State KemSK)
    (supported : result ∈ support ((PqxdhDeploymentSecrecy.handler setup codec checks route serverSeed bounds
      (.inl (.inr (.finish index raw)))).run state)) :
    pendingOf result.2.2.native = Function.update (pendingOf state.2.native) index none := by
  rcases state with ⟨ledger, native⟩
  rw [handler_command, support_map] at supported
  obtain ⟨reached, member, rfl⟩ := supported
  change reached ∈ support ((PqxdhDeploymentNative.onNative (PqxdhRegistrationSchedule.finish setup codec index
    raw)).run native) at member
  rw [onNative_run, support_map] at member
  obtain ⟨step, stepMember, rfl⟩ := member
  dsimp only at pending ⊢
  cases found : native.native.owners[index]? with
  | none => simp only [pendingOf, found, reduceCtorEq] at pending
  | some owner =>
      have active : phaseClass owner.beacon.phase = .initSent := by
        by_contra inactive
        simp only [pendingOf, found, inactive, ite_false, reduceCtorEq] at pending
      obtain ⟨control, prekey, oneTime, kem, phase⟩ : ∃ control prekey oneTime kem,
          owner.beacon.phase = .initSent control prekey oneTime kem := by
        cases phase : owner.beacon.phase with
        | initSent control prekey oneTime kem => exact ⟨control, prekey, oneTime, kem, rfl⟩
        | _ => simp [phase, phaseClass] at active
      change step ∈ support (PqxdhRegistrationSchedule.finish setup codec index raw native.native) at stepMember
      rw [PqxdhRegistrationSchedule.finish_source setup codec index raw native.native owner found,
        support_map] at stepMember
      obtain ⟨finished, finishedMember, rfl⟩ := stepMember
      have terminal := PqxdhRegistrationSchedule.owner_attempt_terminal setup codec (native.native.inits index) raw owner
        control prekey oneTime kem phase native.native.shared finished finishedMember
      have closed : phaseClass finished.1.2.beacon.phase ≠ .initSent := by
        unfold PqxdhRegistrationSchedule.Terminal at terminal
        cases terminalPhase : finished.1.2.beacon.phase <;> simp_all [phaseClass]
      have bound : index < native.native.owners.length := (List.getElem?_eq_some_iff.mp found).1
      funext position
      by_cases same : position = index
      · subst same
        simp only [pendingOf, List.getElem?_set_self bound, closed, ite_false, Function.update_self]
      · simp only [pendingOf, List.getElem?_set_ne (Ne.symm same), Function.update_of_ne same]

/-! ## The adversary-side wrapper -/

/-- The wrapper's step. It keeps, for every owner, the pending bundle it can read from the public bundle bytes it has seen. A bundle is forwarded and its reply updates the view (`afterBundle`). A finish at an owner with a pending bundle and a decodable response becomes one `hash` query on the transcript of that bundle and the decoded response, the gate, and, only when the gate accepts, one `finish` query, after which the owner has no pending bundle; any other finish is answered with nothing and no query. Every other query is forwarded unchanged. -/
noncomputable def wrapImpl (codec : Codec Reader Response) (verify : Verifier) :
    QueryImpl FullSpec (StateT (Nat → Option Phase1Candidate) (OracleComp FullSpec))
  | .inl (.inr (.bundle index)) => fun view => do
      let reply ← (FullSpec.query (.inl (.inr (.bundle index))) : OracleComp FullSpec (Option Pqxdh.Bytes))
      pure (reply, afterBundle codec view index reply)
  | .inl (.inr (.finish index raw)) => fun view =>
      match view index, responseOf codec raw with
      | some init, some response => do
          let digest ← (FullSpec.query (.inl (.inr (.hash (attemptTranscript init response)))) :
            OracleComp FullSpec CtxRomAuth.CtxDigest)
          if verify raw digest then do
            let reply ← (FullSpec.query (.inl (.inr (.finish index raw))) : OracleComp FullSpec (Option Pqxdh.Bytes))
            pure (reply, Function.update view index none)
          else pure (none, view)
      | _, _ => pure (none, view)
  | query => StateT.lift (FullSpec.query query : OracleComp FullSpec _)

/-- The wrapped adversary: the adversary in mode O form run under `wrapImpl` from the view with no pending bundle. It is a mode O adversary of the existing experiment. -/
noncomputable def wrap (codec : Codec Reader Response) (verify : Verifier) (mode : Mode)
    (adversary : OracleComp (ModeSpec mode) X) : OracleComp FullSpec X :=
  Prod.fst <$> (simulateQ (wrapImpl codec verify) (asModeO mode adversary)).run (fun _ => none)

/-- A finish without a pending bundle in the wrapper's view, or with an undecodable response, is answered with nothing and no query. -/
theorem wrap_unhashed (codec : Codec Reader Response) (verify : Verifier) (index : Nat) (raw : Pqxdh.Bytes)
    (view : Nat → Option Phase1Candidate) (unhashed : view index = none ∨ responseOf codec raw = none) :
    (wrapImpl codec verify (.inl (.inr (.finish index raw)))).run view = pure (none, view) := by
  rcases unhashed with missing | undecodable
  · simp only [wrapImpl, StateT.run, missing]
  · simp only [wrapImpl, StateT.run, undecodable]
    cases view index <;> rfl

/-- A finish with a pending bundle in the wrapper's view and a decodable response: one `hash` query on the transcript, the gate, and one `finish` query only when the gate accepts. -/
theorem wrap_hashed (codec : Codec Reader Response) (verify : Verifier) (index : Nat) (raw : Pqxdh.Bytes)
    (view : Nat → Option Phase1Candidate) (init : Phase1Candidate) (response : Pqxdh.SessionTranscript.ResponseFields)
    (pending : view index = some init) (decoded : responseOf codec raw = some response) :
    (wrapImpl codec verify (.inl (.inr (.finish index raw)))).run view = (do
      let digest ← (FullSpec.query (.inl (.inr (.hash (attemptTranscript init response)))) :
        OracleComp FullSpec CtxRomAuth.CtxDigest)
      if verify raw digest then do
        let reply ← (FullSpec.query (.inl (.inr (.finish index raw))) : OracleComp FullSpec (Option Pqxdh.Bytes))
        pure (reply, Function.update view index none)
      else pure (none, view)) := by
  simp only [wrapImpl, StateT.run, pending, decoded]

/-- A forwarded query under the CE handler, read through the wrapper, is the CE handler's answer with the wrapper's view unchanged. -/
theorem lift_step {β : Type} (impl : QueryImpl FullSpec (StateT (PqxdhDeploymentSecrecy.State KemSK) ProbComp))
    (query : FullSpec.Domain) (view : Nat → Option Phase1Candidate) (state : PqxdhDeploymentSecrecy.State KemSK)
    (continuation : (FullSpec.Range query × (Nat → Option Phase1Candidate)) × PqxdhDeploymentSecrecy.State KemSK →
      ProbComp β) :
    ((simulateQ impl ((StateT.lift (FullSpec.query query : OracleComp FullSpec _) :
        StateT (Nat → Option Phase1Candidate) (OracleComp FullSpec) _).run view)).run state >>= continuation) =
      ((impl query).run state >>= fun result => continuation ((result.1, view), result.2)) := by
  simp only [StateT.run_lift, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]

/-- One wrapped step under the CE handler is one step of the retried handler, with the wrapper's view equal to the pending bundles of the native state, for any continuation that agrees on such views. -/
theorem wrap_step {β : Type} (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (serverSeed : IdentitySeed) (bounds : FreshBounds)
    (readBack : PqxdhServerAuthNegativeControl.Phase1ReadBack codec) (verify : Verifier) (query : FullSpec.Domain)
    (state : PqxdhDeploymentSecrecy.State KemSK)
    (left : (FullSpec.Range query × (Nat → Option Phase1Candidate)) × PqxdhDeploymentSecrecy.State KemSK →
      ProbComp β)
    (right : FullSpec.Range query × PqxdhDeploymentSecrecy.State KemSK → ProbComp β)
    (agree : ∀ reply after, left ((reply, pendingOf after.2.native), after) = right (reply, after)) :
    ((simulateQ (PqxdhDeploymentSecrecy.handler setup codec checks route serverSeed bounds)
        ((wrapImpl codec verify query).run (pendingOf state.2.native))).run state >>= left) =
      ((attemptHandler setup codec checks route serverSeed bounds verify query).run state >>= right) := by
  have forwarded : (∀ index, query ≠ .inl (.inr (.bundle index))) →
      (∀ index raw, query ≠ .inl (.inr (.finish index raw))) →
      wrapImpl codec verify query = StateT.lift (FullSpec.query query : OracleComp FullSpec _) →
      ((simulateQ (PqxdhDeploymentSecrecy.handler setup codec checks route serverSeed bounds)
          ((wrapImpl codec verify query).run (pendingOf state.2.native))).run state >>= left) =
        ((attemptHandler setup codec checks route serverSeed bounds verify query).run state >>= right) := by
    intro notBundle notFinish wrapEq
    rw [wrapEq, lift_step, attemptHandler_other setup codec checks route serverSeed bounds verify query notFinish]
    refine bind_congr_of_forall_mem_support _ fun result member => ?_
    rw [← handler_kept setup codec checks route serverSeed bounds query notBundle notFinish state result member]
    exact agree result.1 result.2
  rcases query with (coin | command) | secrecy
  · exact forwarded (fun _ same => by cases same) (fun _ _ same => by cases same) rfl
  · cases command with
    | create pin keyId => exact forwarded (fun _ same => by cases same) (fun _ _ same => by cases same) rfl
    | accept raw => exact forwarded (fun _ same => by cases same) (fun _ _ same => by cases same) rfl
    | build session payload => exact forwarded (fun _ same => by cases same) (fun _ _ same => by cases same) rfl
    | hmac key message => exact forwarded (fun _ same => by cases same) (fun _ _ same => by cases same) rfl
    | hash bytes => exact forwarded (fun _ same => by cases same) (fun _ _ same => by cases same) rfl
    | serverSend keyId plaintext => exact forwarded (fun _ same => by cases same) (fun _ _ same => by cases same) rfl
    | serverRaw raw => exact forwarded (fun _ same => by cases same) (fun _ _ same => by cases same) rfl
    | beaconSend owner plaintext => exact forwarded (fun _ same => by cases same) (fun _ _ same => by cases same) rfl
    | beaconRaw owner raw => exact forwarded (fun _ same => by cases same) (fun _ _ same => by cases same) rfl
    | bundle index =>
        change ((simulateQ (PqxdhDeploymentSecrecy.handler setup codec checks route serverSeed bounds)
            ((FullSpec.query (.inl (.inr (.bundle index))) : OracleComp FullSpec (Option Pqxdh.Bytes)) >>= fun reply =>
              pure (reply, afterBundle codec (pendingOf state.2.native) index reply))).run state >>= left) =
          ((PqxdhDeploymentSecrecy.handler setup codec checks route serverSeed bounds
            (.inl (.inr (.bundle index)))).run state >>= right)
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
          simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
        refine bind_congr_of_forall_mem_support _ fun result member => ?_
        rw [← handler_bundle setup codec checks route serverSeed bounds readBack index state result member]
        exact agree result.1 result.2
    | finish index raw =>
        change ((simulateQ (PqxdhDeploymentSecrecy.handler setup codec checks route serverSeed bounds)
            ((wrapImpl codec verify (.inl (.inr (.finish index raw)))).run (pendingOf state.2.native))).run state >>=
              left) =
          ((attemptFinish setup codec checks route serverSeed bounds verify index raw).run state >>= right)
        cases hview : pendingOf state.2.native index with
        | none =>
            rw [wrap_unhashed codec verify index raw _ (Or.inl hview),
              attemptFinish_unhashed setup codec checks route serverSeed bounds verify index raw state (Or.inl hview)]
            simp only [simulateQ_pure, StateT.run_pure, pure_bind]
            exact agree none state
        | some init =>
            cases hresp : responseOf codec raw with
            | none =>
                rw [wrap_unhashed codec verify index raw _ (Or.inr hresp),
                  attemptFinish_unhashed setup codec checks route serverSeed bounds verify index raw state (Or.inr hresp)]
                simp only [simulateQ_pure, StateT.run_pure, pure_bind]
                exact agree none state
            | some response =>
                rw [wrap_hashed codec verify index raw _ init response hview hresp,
                  attemptFinish_hashed setup codec checks route serverSeed bounds verify index raw state init response
                    hview hresp]
                simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
                  StateT.run_bind, bind_assoc]
                refine bind_congr_of_forall_mem_support _ fun hashed member => ?_
                have hashKept := handler_kept setup codec checks route serverSeed bounds
                  (.inl (.inr (.hash (attemptTranscript init response)))) (fun _ same => by cases same)
                  (fun _ _ same => by cases same) state hashed member
                by_cases gate : verify raw hashed.1 = true
                · simp only [gate, ↓reduceIte, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
                    OracleQuery.cont_query, id_map, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc,
                    pure_bind]
                  refine bind_congr_of_forall_mem_support _ fun finished finishedMember => ?_
                  have closes := handler_finish_closes setup codec checks route serverSeed bounds index raw hashed.2 init
                    (by rw [hashKept, hview]) finished finishedMember
                  rw [hashKept] at closes
                  rw [← closes]
                  exact agree finished.1 finished.2
                · simp only [gate, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
                  rw [← hashKept]
                  exact agree none hashed.2
  · exact forwarded (fun _ same => by cases same) (fun _ _ same => by cases same) rfl

/-- A whole program under the wrapper and the CE handler is the same program under the retried handler, from every state, starting from the view of its pending bundles. -/
theorem wrap_run (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (serverSeed : IdentitySeed) (bounds : FreshBounds)
    (readBack : PqxdhServerAuthNegativeControl.Phase1ReadBack codec) (verify : Verifier) {α : Type}
    (oa : OracleComp FullSpec α) (state : PqxdhDeploymentSecrecy.State KemSK) :
    (fun result => (result.1.1, result.2)) <$>
        (simulateQ (PqxdhDeploymentSecrecy.handler setup codec checks route serverSeed bounds)
          ((simulateQ (wrapImpl codec verify) oa).run (pendingOf state.2.native))).run state =
      (simulateQ (attemptHandler setup codec checks route serverSeed bounds verify) oa).run state := by
  induction oa using OracleComp.inductionOn generalizing state with
  | pure value => simp
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind, map_bind]
      exact wrap_step setup codec checks route serverSeed bounds readBack verify query state _ _
        fun reply after => ih reply after

/-- The initial native state has no pending bundle. -/
theorem pending_initial (created : PqxdhLiveServerConstruction.Created Unit) :
    pendingOf (PqxdhDeploymentNative.initial (KemSK := KemSK) created).native = fun _ => none := by
  funext index
  simp [pendingOf, PqxdhDeploymentNative.initial, PqxdhRegistrationSchedule.initial]

/-- The deployment experiment with the retried finish, run by an adversary, is exactly the existing common deployment experiment in mode O run by its wrapper, outcomes and final states (transcript included) equal, under the Phase 1 read-back contract. -/
theorem attempt_simulation (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (ensureInit : StateT A ProbComp Bool) (identityIndex : Nat)
    (bounds : FreshBounds) (readBack : PqxdhServerAuthNegativeControl.Phase1ReadBack codec) (verify : Verifier)
    (mode : Mode) (adversary : OracleComp (ModeSpec mode) X) :
    attemptGame setup codec checks route ensureInit identityIndex bounds verify mode adversary =
      PqxdhDeploymentSecrecy.game setup codec checks route ensureInit identityIndex bounds .O
        (wrap codec verify mode adversary) := by
  funext runtime
  simp only [attemptGame, PqxdhDeploymentSecrecy.game]
  refine bind_congr fun born => ?_
  rcases born with ⟨_ | created, after⟩
  · rfl
  · dsimp only
    rw [← wrap_run setup codec checks route created.seed bounds readBack verify (asModeO mode adversary)
      (Ledger.empty, PqxdhDeploymentNative.initial created)]
    simp only [pending_initial, wrap, asModeO, simulateQ_map, StateT.run_map, Functor.map_map]

end BeaconcryptCore.Computational.PqxdhDeploymentServerAuthAttempt

/-! ## Checked theorem dependencies -/

/-- info: 'BeaconcryptCore.Computational.PqxdhDeploymentServerAuthAttempt.attemptFinish_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhDeploymentServerAuthAttempt.attemptFinish_native

/-- info: 'BeaconcryptCore.Computational.PqxdhDeploymentServerAuthAttempt.attempt_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhDeploymentServerAuthAttempt.attempt_simulation
