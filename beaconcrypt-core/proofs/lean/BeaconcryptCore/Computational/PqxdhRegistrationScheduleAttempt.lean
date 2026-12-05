-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.PqxdhRegistrationSchedule
import BeaconcryptCore.Computational.PqxdhServerAuthAttempt

/-!
# The registration scheduler with retried registration responses

Since the registration-retry change (`beaconcrypt-core/src/registration.rs`, `RejectedResponse`; `beaconcrypt/src/beacon.rs`, `finish_registration`), a Beacon's finish rejects every response that fails before the pinned Server ML-DSA-65 signature verifies and keeps its pending registration with the same keys; only after verification does a failure abort. This module restates the scheduler's owner finish for that behaviour, alongside the single-shot `PqxdhRegistrationSchedule.ownerFinish`, which is now the finish of an attempt that already passed the pre-verification checks.

- `ownerAttempt`: an InitSent owner with its retained Phase 1 bundle and a decodable response hashes the transcript on the shared BLAKE2b cache (the same read as `ownerFinish`) and evaluates the verification gate (`PqxdhServerAuthAttempt.Verifier`, a public predicate of the response bytes and the digest, without laws). A rejected digest leaves the owner pending and answers nothing; an accepted one runs `ownerFinish`, whose transcript read is then a cache hit. An undecodable response (or, unreachably, a missing bundle) is rejected before hashing with the owner unchanged, as the Rust now does; a non-InitSent owner answers nothing.
- `attempt` and `attemptHandler`: the public slot operation and the registration API with the retried finish.
- `ownerAttempt_outcome` and `attempt_closes` restate `PqxdhRegistrationSchedule.finish_closes`: an active attempt either is a rejection (no reply, the same pending owner at its slot, only the BLAKE2b cache changed) or leaves a terminal owner (acceptance or a post-verification failure).
- `attempt_no_retry` restates `PqxdhRegistrationSchedule.no_retry`: after an attempt that closed the owner, every later attempt and Phase 1 bundle at that slot, in every adaptive continuation, is a pure rejection.

No assumption is used.
-/

open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true

namespace BeaconcryptCore.Computational.PqxdhRegistrationScheduleAttempt
open PqxdhJointIdentity PqxdhJointGapDh PqxdhServerAuthExperiment PqxdhServerAuthNative PqxdhRegistrationSchedule
open PqxdhServerAuthAttempt (Verifier attemptTranscript)
open PqxdhBeaconPhase2Preparation (Word32)
variable {ι : Type} {baseSpec : OracleSpec ι} {KemSK Reader Response : Type}

/-- One owner's retried finish on the shared native state. An InitSent owner with its retained Phase 1 bundle and a decodable response hashes the transcript of that bundle and the response's four fields on the shared BLAKE2b cache, then evaluates the verification gate: a rejected digest answers nothing and keeps the owner pending with the same keys; an accepted digest runs the single-shot `ownerFinish` (whose transcript read is a cache hit), where every later failure aborts. An undecodable response (or a missing bundle) is rejected before hashing with the owner unchanged; a non-InitSent owner answers nothing and is unchanged. -/
noncomputable def ownerAttempt (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (verify : Verifier)
    (retained : Option PqxdhEd25519EufCma.Phase1Candidate) (raw : Pqxdh.Bytes) (owner : Owner KemSK) :
    NativeGame KemSK (Option Pqxdh.Bytes × Owner KemSK) :=
  match owner.beacon.phase with
  | .initSent _ _ _ _ =>
    match retained, responseOf codec raw with
    | some init, some response => do
        let digest ← nativeHash (attemptTranscript init response)
        if verify raw digest then ownerFinish setup codec retained raw owner else pure (none, owner)
    | _, _ => pure (none, owner)
  | _ => pure (none, owner)

/-- Public slot lookup rejects a missing owner; a present slot runs the owner's retried finish with its retained Phase 1 bundle and reinstalls the returned owner. -/
noncomputable def attempt (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (verify : Verifier)
    (index : Nat) (raw : Pqxdh.Bytes) : PqxdhRegistrationSchedule.Game KemSK (Option Pqxdh.Bytes) := do
  let state ← get
  match state.owners[index]? with
  | none => pure none
  | some owner => do
      let result ← onShared (ownerAttempt setup codec verify (state.inits index) raw owner)
      modify fun current => { current with owners := current.owners.set index result.2 }
      pure result.1

/-- The registration API with the retried finish; every other request is answered as by `PqxdhRegistrationSchedule.handler`. -/
noncomputable def attemptHandler (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (checks : Checks) (verify : Verifier) (serverSeed : IdentitySeed) : QueryImpl Spec (PqxdhRegistrationSchedule.Game KemSK)
  | .inl coin => StateT.lift (unifSpec.query coin : ProbComp _)
  | .inr (.create pin keyId) => create setup pin keyId
  | .inr (.bundle index) => bundle setup codec index
  | .inr (.accept raw) => onShared (nativeAccept setup codec checks serverSeed observationScalar raw)
  | .inr (.build index payload) => onShared (nativeBuild setup codec checks index payload)
  | .inr (.finish index raw) => attempt setup codec verify index raw
  | .inr (.hmac key message) => onShared (nativeHmac setup serverSeed observationScalar key message)
  | .inr (.hash bytes) => onShared (nativeHash bytes)
  | .inr (.reveal keyId) => onShared (localState fun state => (revealKernel keyId state, state))

/-- Exact slot equation: a present owner runs its retried finish once with its retained bundle, then the registry holds exactly the returned owner and both shared caches. -/
theorem attempt_source (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (verify : Verifier)
    (index : Nat) (raw : Pqxdh.Bytes) (state : State KemSK) (owner : Owner KemSK)
    (found : state.owners[index]? = some owner) :
    attempt setup codec verify index raw state =
      (fun result => (result.1.1,
        ({ state with shared := result.2, owners := state.owners.set index result.1.2 } : State KemSK))) <$>
      (ownerAttempt setup codec verify (state.inits index) raw owner).run state.shared := by
  change (attempt setup codec verify index raw).run state = _
  simp only [attempt, StateT.run_bind, StateT.run_get, pure_bind, found, onShared_run,
    StateT.run_map, StateT.run_modify, map_pure, bind_pure_comp, Functor.map_map]
  rfl

/-- An absent owner is an ordinary rejection with no hidden work. -/
theorem attempt_missing (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (verify : Verifier)
    (index : Nat) (raw : Pqxdh.Bytes) (state : State KemSK) (missing : state.owners[index]? = none) :
    (attempt setup codec verify index raw).run state = pure (none, state) := by
  simp only [attempt, StateT.run_bind, StateT.run_get, pure_bind, missing, StateT.run_pure]

/-- A terminal owner's retried finish is a pure rejection: no hash, no callback. -/
theorem terminal_ownerAttempt (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (verify : Verifier)
    (retained : Option PqxdhEd25519EufCma.Phase1Candidate) (raw : Pqxdh.Bytes)
    (owner : Owner KemSK) (terminal : Terminal owner) :
    ownerAttempt setup codec verify retained raw owner = pure (none, owner) := by
  cases phase : owner.beacon.phase <;> simp_all [Terminal, ownerAttempt]

/-- A later attempt at a terminal slot retains the exact registry and both shared caches. -/
theorem terminal_attempt (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (verify : Verifier)
    (index : Nat) (raw : Pqxdh.Bytes) (state : State KemSK) (owner : Owner KemSK)
    (found : state.owners[index]? = some owner) (terminal : Terminal owner) :
    attempt setup codec verify index raw state = pure (none, state) := by
  rw [attempt_source setup codec verify index raw state owner found,
    terminal_ownerAttempt setup codec verify (state.inits index) raw owner terminal]
  simp only [StateT.run_pure, map_pure]
  obtain ⟨bound, atIndex⟩ := List.getElem?_eq_some_iff.mp found
  rw [← atIndex, List.set_getElem_self bound]

/-- Every outcome of an active owner's retried finish is either a rejection, which answers nothing, returns the same pending owner and changes only the BLAKE2b cache of the shared state, or leaves a terminal owner (acceptance, or a failure after verification). This replaces, for retried responses, the single-shot statement that every active finish ends terminal (`PqxdhRegistrationSchedule.owner_attempt_terminal`). -/
theorem ownerAttempt_outcome (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (verify : Verifier)
    (retained : Option PqxdhEd25519EufCma.Phase1Candidate) (raw : Pqxdh.Bytes) (owner : Owner KemSK)
    (control : pqxdh.BeaconInitSent) (prekey oneTime : ScalarBytes)
    (kem : PqxdhKemIndCca.MlKem768PublicKey × KemSK)
    (active : owner.beacon.phase = .initSent control prekey oneTime kem)
    (state : NativeState KemSK) (result : (Option Pqxdh.Bytes × Owner KemSK) × NativeState KemSK)
    (supported : result ∈ support ((ownerAttempt setup codec verify retained raw owner).run state)) :
    (result.1 = (none, owner) ∧ result.2 = (state.1, { state.2 with ctx := result.2.2.ctx })) ∨
      Terminal result.1.2 := by
  have unhashed : result = ((none, owner), state) →
      (result.1 = (none, owner) ∧ result.2 = (state.1, { state.2 with ctx := result.2.2.ctx })) ∨
        Terminal result.1.2 := by
    rintro rfl
    exact Or.inl ⟨rfl, rfl⟩
  cases retained with
  | none =>
      simp only [ownerAttempt, active, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      exact unhashed supported
  | some init =>
      cases decoded : responseOf codec raw with
      | none =>
          simp only [ownerAttempt, active, decoded, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
          exact unhashed supported
      | some response =>
          simp only [ownerAttempt, active, decoded, StateT.run_bind, mem_support_bind_iff] at supported
          obtain ⟨hashed, hashRun, supported⟩ := supported
          simp only [nativeHash, StateT.run, support_map, Set.mem_image] at hashRun
          obtain ⟨drawn, _, rfl⟩ := hashRun
          split at supported
          · exact Or.inr (owner_attempt_terminal setup codec (some init) raw owner control prekey oneTime kem active
              _ result supported)
          · rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
            subst supported
            exact Or.inl ⟨rfl, rfl⟩

/-- An active retried finish at a public slot either is a rejection, with no reply and the same pending owner at that slot, or reinstalls a terminal owner at that slot. This restates `PqxdhRegistrationSchedule.finish_closes`: an undecodable or unverified response no longer closes the owner; acceptance and post-verification failures still do. -/
theorem attempt_closes (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (verify : Verifier)
    (index : Nat) (raw : Pqxdh.Bytes) (state : State KemSK) (owner : Owner KemSK)
    (found : state.owners[index]? = some owner) (control : pqxdh.BeaconInitSent)
    (prekey oneTime : ScalarBytes) (kem : PqxdhKemIndCca.MlKem768PublicKey × KemSK)
    (active : owner.beacon.phase = .initSent control prekey oneTime kem)
    (result : Option Pqxdh.Bytes × State KemSK)
    (supported : result ∈ support (attempt setup codec verify index raw state)) :
    (result.1 = none ∧ result.2.owners[index]? = some owner) ∨
      ∃ closed, result.2.owners[index]? = some closed ∧ Terminal closed := by
  rw [attempt_source setup codec verify index raw state owner found] at supported
  simp only [support_map, Set.mem_image] at supported
  obtain ⟨reached, reach, rfl⟩ := supported
  have slot : (state.owners.set index reached.1.2)[index]? = some reached.1.2 := by
    simp only [List.getElem?_set_self', found]
    rfl
  rcases ownerAttempt_outcome setup codec verify (state.inits index) raw owner control prekey oneTime kem active
      state.shared reached reach with ⟨rejected, _⟩ | terminal
  · refine Or.inl ⟨by simp only [rejected], ?_⟩
    rw [slot, rejected]
  · exact Or.inr ⟨reached.1.2, slot, terminal⟩

/-- Every request of the retried registration API preserves an already terminal owner at its exact slot. -/
theorem attempt_handler_terminal (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (checks : Checks) (verify : Verifier) (serverSeed : IdentitySeed) (query : Spec.Domain)
    (index : Nat) (owner : Owner KemSK) (state : State KemSK)
    (result : Spec.Range query × State KemSK)
    (found : state.owners[index]? = some owner) (terminal : Terminal owner)
    (supported : result ∈ support ((attemptHandler setup codec checks verify serverSeed query).run state)) :
    result.2.owners[index]? = some owner := by
  have other : attemptHandler setup codec checks verify serverSeed query = handler setup codec checks serverSeed query →
      result.2.owners[index]? = some owner := fun same => by
    rw [same] at supported
    exact handler_terminal setup codec checks serverSeed query index owner state result found terminal supported
  rcases query with coin | request
  · exact other rfl
  cases request with
  | finish selected raw =>
      by_cases same : selected = index
      · subst same
        simp only [attemptHandler, StateT.run, terminal_attempt setup codec verify selected raw state owner found terminal,
          support_pure, Set.mem_singleton_iff] at supported
        simpa only [supported] using found
      · cases selectedFound : state.owners[selected]? with
        | none =>
            simp only [attemptHandler, attempt_missing setup codec verify selected raw state selectedFound,
              support_pure, Set.mem_singleton_iff] at supported
            simpa only [supported] using found
        | some selectedOwner =>
            simp only [attemptHandler, StateT.run,
              attempt_source setup codec verify selected raw state selectedOwner selectedFound,
              support_map, Set.mem_image] at supported
            obtain ⟨reached, _, rfl⟩ := supported
            simpa only [List.getElem?_set_ne same] using found
  | create pin keyId => exact other rfl
  | bundle selected => exact other rfl
  | accept raw => exact other rfl
  | build session payload => exact other rfl
  | hmac key message => exact other rfl
  | hash bytes => exact other rfl
  | reveal keyId => exact other rfl

/-- Every finite adaptive continuation of the retried registration API retains a terminal owner at its slot. -/
theorem attempt_program_terminal {Result : Type} (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (checks : Checks) (verify : Verifier) (serverSeed : IdentitySeed) (program : OracleComp Spec Result)
    (index : Nat) (owner : Owner KemSK) (state : State KemSK) (result : Result × State KemSK)
    (found : state.owners[index]? = some owner) (terminal : Terminal owner)
    (supported : result ∈ support ((simulateQ (attemptHandler setup codec checks verify serverSeed) program).run state)) :
    result.2.owners[index]? = some owner := by
  exact run_rel (attemptHandler setup codec checks verify serverSeed)
    (fun before after => before.owners[index]? = some owner → after.owners[index]? = some owner)
    (fun _ present => present) (fun _ _ _ first second present => second (first present))
    (fun query before reached member present =>
      attempt_handler_terminal setup codec checks verify serverSeed query index owner before reached present terminal
        member)
    program state result supported found

/-- After an attempt that closed the owner, which by `attempt_closes` is an attempt that passed the verification gate and then was accepted or failed, every later adaptive continuation of the retried registration API leaves both the retried finish and the Phase 1 bundle at that slot as exact pure rejections. This restates `PqxdhRegistrationSchedule.no_retry`, which now holds only after verification: a rejected attempt keeps the owner pending (`attempt_closes`). -/
theorem attempt_no_retry {Result : Type} (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (checks : Checks) (verify : Verifier) (serverSeed : IdentitySeed) (index : Nat) (raw retry : Pqxdh.Bytes)
    (state : State KemSK) (first : Option Pqxdh.Bytes × State KemSK)
    (attempted : first ∈ support (attempt setup codec verify index raw state))
    (closed : ∃ owner, first.2.owners[index]? = some owner ∧ Terminal owner)
    (program : OracleComp Spec Result) (last : Result × State KemSK)
    (continued : last ∈ support ((simulateQ (attemptHandler setup codec checks verify serverSeed) program).run first.2)) :
    attempt setup codec verify index retry last.2 = pure (none, last.2) ∧
      bundle setup codec index last.2 = pure (none, last.2) := by
  have _ := attempted
  obtain ⟨owner, present, terminal⟩ := closed
  have retained := attempt_program_terminal setup codec checks verify serverSeed program index owner first.2 last
    present terminal continued
  exact ⟨terminal_attempt setup codec verify index retry last.2 owner retained terminal,
    terminal_bundle_call setup codec index last.2 owner retained terminal⟩

end BeaconcryptCore.Computational.PqxdhRegistrationScheduleAttempt

/-! ## Checked theorem dependencies -/

/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationScheduleAttempt.ownerAttempt_outcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationScheduleAttempt.ownerAttempt_outcome

/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationScheduleAttempt.attempt_closes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationScheduleAttempt.attempt_closes

/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationScheduleAttempt.attempt_no_retry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationScheduleAttempt.attempt_no_retry
