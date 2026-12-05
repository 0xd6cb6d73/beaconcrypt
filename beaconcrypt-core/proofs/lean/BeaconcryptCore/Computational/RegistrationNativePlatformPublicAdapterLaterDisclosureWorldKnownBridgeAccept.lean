-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeRun
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownCount
/-! The World Accept callback for the Bridge run invariant (A-FA-17 step V3, clauses 1 and 2).

* Driver tail: after the Server encapsulation the root-reference driver issues no further KEM operation; a completed Server token carries the word of the frame it started from in its reference and the encapsulation ciphertext in its agreement (`ref_drive_tail`); a rejected frame never completes (`ref_drive_rejected`).
* Exposed atom: a Server driver run of the exposed World agreement from provider phase `none`, for an authenticated Init whose PQ key is the challenge key, completes only with a token whose reference word is the atom and whose ciphertext is the challenge (`server_drive_atom`). Outside the exposed Accept the World agreement never sets the provider phase, and it never changes the live store, the parsed-Accept counter or the owners (`driver_query_quiet`).
* Accept callback: after the tick, counter, owners and (outside the exposed Accept) an unset provider phase are kept; the live store is kept unless a handle is returned; a returned handle is the store length and appends exactly one token, which comes from an authenticated Init (`Authenticates`) and, in the exposed Accept from phase `none` with the challenge key, is atom with the challenge ciphertext (`TokFact`, `AccPost`, `acc_accept`).
* Lifts: the decorated template Accept (`template_accept`) and the native Accept query against any World (`native_accept`), where the raw Init is parsed on the canonical concrete wire and the mode is exposed exactly when the parsed-Accept counter equals `selectedAccept`. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativeSecretWord (Key Word)
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
local notation "wordAdvance" => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance
local notation "wordContinue" => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith

/-! ## The agreement tail after encapsulation (bare support) -/

private def ServerInput : agreement.AgreementInput → Prop
  | .Server _ _ _ _ => True
  | .Beacon _ _ _ _ => False

private def StateCt (ciphertext : Array Std.U8 1088#usize) (state : agreement.AgreementState) : Prop :=
  match state.input with
  | .Server _ _ _ _ => state.kem_ciphertext = ciphertext
  | .Beacon _ _ _ _ => True

private def CandidateCt (ciphertext : Array Std.U8 1088#usize) : agreement.AgreementCandidate → Prop
  | .Server candidate _ => candidate.kem_ciphertext = ciphertext
  | .Beacon _ _ _ => True

/-- Agreement phases after the Server encapsulation of `ciphertext`: no KEM operation is reachable from them and the Server ciphertext is kept. -/
private def AtomTail (ciphertext : Array Std.U8 1088#usize) : agreement.AgreementEffect → Prop
  | .ConvertPublic pending => ServerInput pending.state.input ∧ pending.state.kem_ciphertext = ciphertext
  | .ConvertSecret pending => ServerInput pending.state.input ∧ pending.state.kem_ciphertext = ciphertext
  | .Dh pending => StateCt ciphertext pending.state
  | .RootKdf pending => CandidateCt ciphertext pending.candidate
  | .Rejected _ | .BeaconComplete _ => True
  | .ServerComplete completed => completed.pending.kem_ciphertext = ciphertext
  | _ => False

section Tail
variable (ciphertext : Array Std.U8 1088#usize)

private theorem tail_bind {A : Type} (work : RustM A) (next : A → RustM agreement.AgreementEffect)
    (final : agreement.AgreementEffect)
    (each : ∀ value effect, next value = .ok effect → AtomTail ciphertext effect)
    (finished : (work >>= next) = .ok final) : AtomTail ciphertext final := by
  cases work with
  | ok value => exact each value final finished
  | fail error => cases finished
  | div => cases finished

private theorem finish_tail (state : agreement.AgreementState) (final : agreement.AgreementEffect)
    (prior : StateCt ciphertext state)
    (finished : agreement.finish_dh state = .ok final) : AtomTail ciphertext final := by
  cases input : state.input with
  | Server control status registration binding =>
    obtain ⟨root, rootRun⟩ := BeaconcryptCore.PanicFreedom.build_root_key_input_ok
      (BeaconcryptCore.Refinement.KeyAgreement.stateSecrets state)
    obtain ⟨rid, ridRun⟩ := BeaconcryptCore.PanicFreedom.registration_id_ok registration
    simp only [BeaconcryptCore.Refinement.KeyAgreement.stateSecrets] at rootRun
    simp only [StateCt, input] at prior
    cases status <;> cases root <;>
      simp only [agreement.finish_dh, input, ratchet.RatchetChain.as_bytes, bind_tc_ok,
        session.RegistrationBinding.impl.server_pin, session.ServerAuthenticationPin.impl.binding,
        pqxdh.server_accept, pqxdh.validate_registration_status, rootRun, ridRun] at finished <;>
      cases RustM.ok.inj finished <;> first | exact prior | trivial
  | Beacon control binding response application =>
    obtain ⟨prepared, preparedRun⟩ := BeaconcryptCore.PanicFreedom.beacon_prepare_finish_ok control
      { response_server_identity := response.identity_key, assigned_key_id := response.key_id,
        shared_secrets := { dh1 := state.dh1.bytes, dh2 := state.dh2.bytes, dh3 := state.dh3.bytes, dh4 := state.dh4.bytes, kem_shared_secret := state.kem.bytes } }
    simp only [agreement.finish_dh, ratchet.RatchetChain.as_bytes, bind_tc_ok, input, preparedRun] at finished
    cases prepared with
    | Ok candidate => cases RustM.ok.inj finished; trivial
    | Err error =>
      simp only [bind_tc_ok, pqxdh.beacon_abort_init] at finished
      cases RustM.ok.inj finished
      trivial

private theorem dh_tail (pending : agreement.DhPending)
    (reply : core.option.Option (Array Std.U8 32#usize)) (effect : agreement.AgreementEffect)
    (prior : StateCt ciphertext pending.state)
    (resumed : pending.resume reply = .ok effect) : AtomTail ciphertext effect := by
  cases reply with
  | none =>
    simp only [agreement.DhPending.resume, BeaconcryptCore.Refinement.KeyAgreement.rejection_refines] at resumed
    cases resumed
    trivial
  | some value =>
    cases position : pending.position
    all_goals simp only [agreement.DhPending.resume, position, ratchet.RatchetChain.from_bytes, bind_tc_ok] at resumed
    all_goals first
      | exact finish_tail ciphertext { pending.state with dh4 := ⟨value⟩ } effect prior resumed
      | cases resumed; exact prior


private theorem advance_tail (word : RegistrationNativeSecretWord.Word) (result : RustM agreement.AgreementEffect)
    (final : Frame) (each : ∀ effect, result = .ok effect → AtomTail ciphertext effect)
    (same : wordAdvance word result = .ok final) : AtomTail ciphertext final.skeleton ∧ final.word = word := by
  cases result with
  | fail error => cases same
  | div => cases same
  | ok effect => cases same; exact ⟨each effect rfl, rfl⟩


private theorem single_tail {Q : Type} (request : RustM Q)
    (query : Q → RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Request)
    (resume : (selected : Q) → RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range (query selected) →
      RustM agreement.AgreementEffect)
    (word : RegistrationNativeSecretWord.Word) (final : Frame)
    (each : ∀ selected reply effect, resume selected reply = .ok effect → AtomTail ciphertext effect)
    (supported : .ok final ∈ support (wordContinue request (fun selected => do
      let reply ← (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.query (query selected) :
        OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec _)
      pure (wordAdvance word (resume selected reply))))) :
    AtomTail ciphertext final.skeleton ∧ final.word = word := by
  cases request with
  | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith] at supported
  | div => simp [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith] at supported
  | ok selected =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith, mem_support_bind_iff] at supported
    exact let ⟨reply, _queried, returned⟩ := supported
      advance_tail ciphertext word (resume selected reply) final (each selected reply)
        ((mem_support_pure_iff _ _).mp returned).symm


private theorem root_tail (pending : agreement.RootKdfPending)
    (reply : core.option.Option (Array Std.U8 32#usize)) (effect : agreement.AgreementEffect)
    (prior : CandidateCt ciphertext pending.candidate)
    (resumed : pending.resume reply = .ok effect) : AtomTail ciphertext effect := by
  cases reply with
  | none =>
    rw [BeaconcryptCore.Refinement.KeyAgreement.root_failure_refines] at resumed
    cases candidate : pending.candidate <;> simp only [candidate] at resumed <;> cases resumed <;> trivial
  | some value =>
    rw [BeaconcryptCore.Refinement.KeyAgreement.root_success_refines] at resumed
    cases candidate : pending.candidate <;> simp only [candidate] at resumed <;> cases resumed
    all_goals first | exact True.intro | simpa only [AtomTail, CandidateCt, candidate] using prior


private theorem public_tail (state : agreement.AgreementState)
    (reply : core.option.Option (Array Std.U8 32#usize)) (effect : agreement.AgreementEffect)
    (prior : ServerInput state.input ∧ state.kem_ciphertext = ciphertext)
    (resumed : agreement.PublicConversionPending.resume ⟨state⟩ reply = .ok effect) : AtomTail ciphertext effect := by
  cases reply <;> simp_all [agreement.PublicConversionPending.resume,
    BeaconcryptCore.Refinement.KeyAgreement.rejection_refines, AtomTail, StateCt]
  all_goals subst effect; first | exact True.intro | exact ⟨prior.1, rfl⟩


private theorem secret_tail (state : agreement.AgreementState) (reply : Bool)
    (effect : agreement.AgreementEffect) (prior : ServerInput state.input ∧ state.kem_ciphertext = ciphertext)
    (resumed : agreement.SecretConversionPending.resume ⟨state⟩ reply = .ok effect) : AtomTail ciphertext effect := by
  cases input : state.input <;> cases reply <;> simp_all [agreement.SecretConversionPending.resume,
    BeaconcryptCore.Refinement.KeyAgreement.rejection_refines, ServerInput, AtomTail, StateCt]
  all_goals subst effect; first | exact True.intro | simpa only [AtomTail, StateCt, input] using prior


private theorem step_tail (initial final : Frame) (prior : AtomTail ciphertext initial.skeleton)
    (supported : .ok final ∈ support (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step initial)) :
    AtomTail ciphertext final.skeleton ∧ final.word = initial.word := by
  rcases initial with ⟨skeleton, word⟩
  cases skeleton with
  | Dh original =>
    let pending : agreement.DhPending :=
      ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem original.state
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, original.position⟩
    exact single_tail ciphertext pending.request (fun request => (.dh request, word)) (fun _ => pending.resume) word final
      (fun _ reply effect same => dh_tail ciphertext pending reply effect prior same) supported
  | RootKdf original =>
    let pending := RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending original
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
    have nextPrior : CandidateCt ciphertext pending.candidate := by
      cases candidateEq : original.candidate with
      | Server candidate binding =>
        simpa only [pending, RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending,
          RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.candidate,
          AtomTail, CandidateCt, candidateEq] using prior
      | Beacon candidate binding application =>
        simp only [pending, RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending,
          RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.candidate,
          CandidateCt, candidateEq]
    exact single_tail ciphertext pending.request (fun request => (.root request, word)) (fun _ => pending.resume) word final
      (fun _ reply effect same => root_tail ciphertext pending reply effect nextPrior same) supported
  | ConvertPublic original =>
    let pending : agreement.PublicConversionPending :=
      ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem original.state
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
    exact single_tail ciphertext pending.public_key (fun request => (.convertPublic request, word)) (fun _ => pending.resume) word final
      (fun _ reply effect same => public_tail ciphertext pending.state reply effect prior same) supported
  | ConvertSecret original =>
    let pending : agreement.SecretConversionPending :=
      ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem original.state
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
    exact single_tail ciphertext pending.secret_role (fun request => (.convertSecret request, word)) (fun _ => pending.resume) word final
      (fun _ reply effect same => secret_tail ciphertext pending.state reply effect prior same) supported
  | GenerateEphemeral _ | Encapsulate _ | Decapsulate _ => exact False.elim prior
  | Rejected _ | ServerComplete _ | BeaconComplete _ =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, mem_support_pure_iff] at supported
    cases supported
    exact ⟨prior, rfl⟩


/-- The root-reference driver from a post-encapsulation Server phase completes only with the word of its starting frame, and a completed Server token carries that word in its reference and the encapsulation ciphertext in its agreement. -/
private theorem ref_drive_tail_aux (fuel : Nat) : ∀ (initial : Frame), AtomTail ciphertext initial.skeleton →
    ∀ out ∈ support (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel initial),
      ∀ word completion, out = .ok (.completed word completion) →
        word = initial.word ∧ ∀ ready, completion = .server ready →
          ready.reference.word = initial.word ∧ ready.agreement.pending.kem_ciphertext = ciphertext := by
  induction fuel with
  | zero =>
    intro initial _ out hout word completion same
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, mem_support_pure_iff] at hout
    subst hout
    cases same
  | succ fuel ih =>
    intro initial prior out hout word completion same
    rcases initial with ⟨skeleton, start⟩
    cases skeleton
    case RootKdf original =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, support_map] at hout
      obtain ⟨done, hdone, rfl⟩ := hout
      simp only [RustM.ok.injEq, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome.completed.injEq]
        at same
      obtain ⟨rfl, rfl⟩ := same
      refine ⟨rfl, fun ready found => ?_⟩
      have inner := support_simulate_subset _ _ hdone
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program, support_map] at inner
      obtain ⟨present, -, rfl⟩ := inner
      unfold RegistrationNativePlatformPublicAdapterArchivalRootReference.resume at found
      split at found
      · split at found
        · rename_i candidate binding candidateEq
          cases found
          refine ⟨rfl, ?_⟩
          cases originalEq : original.candidate with
          | Server candidate' binding' =>
            simp only [RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending,
              RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.candidate, originalEq] at candidateEq
            cases candidateEq
            simpa only [AtomTail, CandidateCt, originalEq] using prior
          | Beacon candidate' binding' application =>
            simp only [RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending,
              RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.candidate, originalEq] at candidateEq
            cases candidateEq
        · cases found
      · split at found <;> cases found
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, mem_support_bind_iff] at hout
      obtain ⟨result, hresult, hout⟩ := hout
      have stepped := support_simulate_subset _ _ hresult
      cases result with
      | ok next =>
        obtain ⟨nextTail, nextWord⟩ := step_tail ciphertext _ next prior stepped
        obtain ⟨first, second⟩ := ih next nextTail out hout word completion same
        exact ⟨first.trans nextWord, fun ready found => ⟨(second ready found).1.trans nextWord, (second ready found).2⟩⟩
      | fail error =>
        simp only [mem_support_pure_iff] at hout
        subst hout
        cases same
      | div =>
        simp only [mem_support_pure_iff] at hout
        subst hout
        cases same

end Tail

/-- A rejected frame never completes. -/
theorem ref_drive_rejected (fuel : Nat) (reason : core.option.Option pqxdh.BeaconAborted) (word : Word) :
    ∀ out ∈ support (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel ⟨.Rejected reason, word⟩),
      ∀ final completion, out ≠ .ok (.completed final completion) := by
  induction fuel with
  | zero =>
    intro out hout final completion same
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, mem_support_pure_iff] at hout
    subst hout
    cases same
  | succ fuel ih =>
    intro out hout final completion
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, simulateQ_pure, pure_bind] at hout
    exact ih out hout final completion

/-- The root-reference driver from a post-encapsulation Server phase: a completed Server token carries the word of the starting frame in its reference. -/
theorem ref_drive_tail (fuel : Nat) (state : agreement.AgreementState) (control : pqxdh.ServerState)
    (status : pqxdh.RegistrationStatus) (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (word : Word) :
    ∀ out ∈ support (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel
      ⟨.ConvertPublic ⟨{ state with input := .Server control status registration binding }⟩, word⟩),
      ∀ final ready, out = .ok (.completed final (.server ready)) →
        ready.reference.word = word ∧ ready.agreement.pending.kem_ciphertext = state.kem_ciphertext := by
  intro out hout final ready same
  exact (ref_drive_tail_aux state.kem_ciphertext fuel
    ⟨.ConvertPublic ⟨{ state with input := .Server control status registration binding }⟩, word⟩ ⟨trivial, rfl⟩ out hout
    final (.server ready) same).2 ready rfl

/-! ## The exposed World Server agreement -/

section Server
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)

attribute [local irreducible] RegistrationAuthenticationExecutor.execute registration.begin_init_authentication

local notation "serverOld" exposed => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
  (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer (n := n) (mlSource := mlSource)
    (P := P) setup checks representation seed selected pairs publicKey challenge exposed)

/-- The tail Server agreement changes the provider only at an encapsulation. -/
theorem tail_other_provider (exposed : Bool) (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (notEncap : ∀ key, query.1 ≠ .encapsulate key)
    (t : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) (r)
    (hr : r ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail setup checks
      representation seed selected pairs publicKey challenge exposed query).run t)) :
    r.2.provider = t.provider := by
  rw [agreement_tail_run] at hr
  rcases query with ⟨request, current⟩
  cases request
  case encapsulate key => exact absurd rfl (notEncap key)
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query, simulateQ_pure,
    StateT.run_pure, mem_support_pure_iff] at hr
  all_goals first
    | (subst hr; rfl)
    | (simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, StateT.run,
        support_map] at hr
       obtain ⟨q, -, rfl⟩ := hr
       rfl)

/-- The World Server agreement changes the provider only at an encapsulation. -/
theorem server_other_provider (exposed : Bool) (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (notEncap : ∀ key, query.1 ≠ .encapsulate key) (s : State n mlSource KemSK P) (y)
    (hy : y ∈ support (((serverOld exposed) query).run s)) : y.2.provider = s.provider := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld, StateT.run, support_map] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  exact tail_other_provider setup checks representation seed selected pairs publicKey challenge exposed query notEncap _ r
    (count_coins_support _ r hr)

/-- The exposed World Server encapsulation from provider phase `none` of the challenge key answers the challenge with the atom word. -/
theorem server_encap_atom (key : Std.Array Std.U8 1184#usize) (word : Word) (s : State n mlSource KemSK P)
    (unused : s.provider.2 = none) (matching : RegistrationRootInput.pqKey key = publicKey) (y)
    (hy : y ∈ support (((serverOld true) (.encapsulate (.Some key), word)).run s)) :
    ∀ ciphertext next, y.1 = .Some (ciphertext, next) →
      next = .atom ∧ ciphertext = PqxdhAcceptedRegistration.ciphertextArray challenge := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld, StateT.run, support_map] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  have inner := count_coins_support _ r hr
  rw [agreement_tail_run] at inner
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server] at inner
  split_ifs at inner with checked
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate, simulateQ_map,
      simulateQ_spec_query, StateT.run_map, support_map] at inner
    obtain ⟨q, hq, rfl⟩ := inner
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, ite_true,
      StateT.run, support_map] at hq
    obtain ⟨e, he, rfl⟩ := hq
    have phase : (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail s).provider =
        ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail s).provider.1, none) :=
      Prod.ext rfl unused
    rw [phase] at he
    simp only [RegistrationNativeSecretWordKemEarly.early, matching, mem_support_bind_iff] at he
    obtain ⟨-, -, x, rfl, rfl⟩ := he
    intro ciphertext next same
    cases same
    exact ⟨rfl, rfl⟩
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at inner
    subst inner
    intro ciphertext next same
    cases same

/-- A reached outcome of a simulated stateful run is reachable in the bare computation. -/
theorem bare_of_run {σ ι' α : Type} {spec : OracleSpec ι'} {κ : Type} {spec' : OracleSpec κ}
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (work : OracleComp spec α) (s : σ) (y : α × σ)
    (hy : y ∈ support ((simulateQ impl work).run s)) : y.1 ∈ support work :=
  OracleComp.support_simulateQ_run'_subset impl work s (by
    rw [StateT.run'_eq, support_map]
    exact ⟨y, hy, rfl⟩)

/-- The exposed World Server driver, started from provider phase `none` for an authenticated Init carrying the challenge key, completes only with a token whose reference word is the atom. -/
theorem server_drive_atom (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (control : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit)
    (matching : RegistrationRootInput.pqKey authenticated.registration.beacon_pq_public_key = publicKey)
    (s : State n mlSource KemSK P) (unused : s.provider.2 = none) :
    ∀ y ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac
      (serverOld true)) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control .Fresh authenticated)).run s),
      ∀ final ready, y.1 = .ok (.completed final (.server ready)) →
        ready.reference.word = .atom ∧
          ready.agreement.pending.kem_ciphertext = PqxdhAcceptedRegistration.ciphertextArray challenge := by
  intro y hy final ready same
  let initialState : agreement.AgreementState :=
    { input := .Server control .Fresh authenticated.registration authenticated.binding
      remote_identity := RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
      ephemeral_public_key := RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
      kem_ciphertext := Array.repeat 1088#usize 0#u8
      dh1 := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
      dh2 := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
      dh3 := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
      dh4 := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
      kem := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ }
  change y ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac
    (serverOld true)) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive 9
      ⟨.GenerateEphemeral ⟨initialState⟩, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩)).run s) at hy
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive] at hy
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, old_lift_simulate] at hy
  obtain ⟨⟨firstResult, middle⟩, firstSource, rest⟩ := hy
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, agreement.EphemeralPending.role,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith, simulateQ_bind, simulateQ_spec_query,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at firstSource
  obtain ⟨⟨generated, first⟩, generateSource, firstEq⟩ := firstSource
  have firstUnused : first.provider.2 = none := by
    rw [server_other_provider setup checks representation seed selected pairs publicKey challenge true _
      (fun _ same => by cases same) s _ generateSource]
    exact unused
  rcases Prod.mk.inj firstEq with ⟨rfl, rfl⟩
  cases generated with
  | none =>
    change y ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac
      (serverOld true)) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive 8
        ⟨.Rejected .None, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩)).run middle) at rest
    exact absurd same (ref_drive_rejected 8 _ _ y.1 (bare_of_run _ _ _ y rest) final _)
  | some ephemeral =>
    let encapState : agreement.AgreementState :=
      { RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem initialState
          RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with ephemeral_public_key := ephemeral }
    change y ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac
      (serverOld true)) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive 8
        ⟨.Encapsulate ⟨encapState⟩, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩)).run middle) at rest
    rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive] at rest
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, old_lift_simulate] at rest
    obtain ⟨⟨encapResult, second⟩, encapSource, tailSource⟩ := rest
    simp only [encapState, initialState, RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem, bind_tc_ok,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, agreement.EncapsulationPending.public_key,
      pqxdh.VerifiedInitKex.impl.beacon_pq_public_key, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at encapSource
    obtain ⟨⟨encapsulated, inside⟩, getterSource, encapFinish⟩ := encapSource
    cases encapsulated with
    | none =>
      change (encapResult, second) ∈ support (pure (.ok ⟨.Rejected .None,
        RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩, inside)) at encapFinish
      rcases Prod.mk.inj ((mem_support_pure_iff _ _).mp encapFinish) with ⟨rfl, rfl⟩
      change y ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac
        (serverOld true)) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive 7
          ⟨.Rejected .None, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩)).run second) at tailSource
      exact absurd same (ref_drive_rejected 7 _ _ y.1 (bare_of_run _ _ _ y tailSource) final _)
    | some pair =>
      have encapsulated := server_encap_atom setup checks representation seed selected pairs publicKey challenge
        authenticated.registration.beacon_pq_public_key RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial middle
        firstUnused matching _ getterSource pair.1 pair.2 rfl
      let tailState : agreement.AgreementState :=
        { RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem encapState
            RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with
          kem_ciphertext := pair.1, kem := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ }
      change (encapResult, second) ∈ support (pure (.ok ⟨.ConvertPublic ⟨tailState⟩, pair.2⟩, inside)) at encapFinish
      rcases Prod.mk.inj ((mem_support_pure_iff _ _).mp encapFinish) with ⟨rfl, rfl⟩
      change y ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac
        (serverOld true)) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive 7
          ⟨.ConvertPublic ⟨tailState⟩, pair.2⟩)).run second) at tailSource
      obtain ⟨word, ciphertext⟩ := ref_drive_tail 7 tailState control .Fresh authenticated.registration
        authenticated.binding pair.2 y.1 (bare_of_run _ _ _ y tailSource) final ready same
      exact ⟨word.trans encapsulated.1, ciphertext.trans encapsulated.2⟩


/-- The early provider keeps its phase on a pool query. -/
theorem early_pool_phase (query : (RegistrationNativeSecretWordKemInterface.WordPoolSpec KemSK).Domain)
    (before : RegistrationNativeSecretWordKemProvider.State KemSK) (y)
    (hy : y ∈ support ((RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
      (.inr (.inl query))).run before)) : y.2.2 = before.2 := by
  rcases before with ⟨pool, phase⟩
  cases phase <;>
    simp only [RegistrationNativeSecretWordKemEarly.early, RegistrationNativeSecretWordKemProvider.ordinary, StateT.run,
      support_map] at hy <;>
    obtain ⟨r, -, rfl⟩ := hy <;> rfl

/-- The tail Server agreement keeps the counter and the owners, and outside the exposed Accept an unset provider phase. -/
theorem tail_quiet (exposed : Bool) (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (t : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) (r)
    (hr : r ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail setup checks
      representation seed selected pairs publicKey challenge exposed query).run t)) :
    r.2.parsedAccepts = t.parsedAccepts ∧ r.2.beacons = t.beacons ∧
      (t.provider.2 = none → exposed = false → r.2.provider.2 = none) := by
  rw [agreement_tail_run] at hr
  refine simulateQ_run_preserves_inv_of_query _
    (fun u => u.parsedAccepts = t.parsedAccepts ∧ u.beacons = t.beacons ∧
      (t.provider.2 = none → exposed = false → u.provider.2 = none)) ?_ _ _ ⟨rfl, rfl, fun unset _ => unset⟩ r hr
  intro q u held z hz
  rcases q with (q | q | key) | q
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, StateT.run,
      support_map] at hz
    obtain ⟨w, -, rfl⟩ := hz
    exact held
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, StateT.run,
      support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    refine ⟨held.1, held.2.1, fun unset quiet => ?_⟩
    change w.2.2 = none
    rw [early_pool_phase setup selected pairs publicKey challenge q u.provider w hw]
    exact held.2.2 unset quiet
  · cases exposed
    · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, Bool.false_eq_true,
        ite_false, StateT.run_lift, mem_support_bind_iff, mem_support_pure_iff] at hz
      obtain ⟨w, -, rfl⟩ := hz
      exact held
    · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, ite_true,
        StateT.run, support_map] at hz
      obtain ⟨w, -, rfl⟩ := hz
      exact ⟨held.1, held.2.1, fun _ quiet => by cases quiet⟩
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, StateT.run_pure,
      mem_support_pure_iff] at hz
    subst hz
    exact held

/-! ## The World Accept callback -/

/-- An Init packet is authenticated to `authenticated` by the World authentication leaf (`authEnv`, the extracted controller under the World callbacks with the actual Ed25519 and ML-DSA verification) under some pin. -/
def Authenticates (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (packet : registration.InitPacket)
    (authenticated : registration.AuthenticatedInit) : Prop :=
  ∃ pin result, result ∈ support
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv (n := n) crypto verify pin packet) ∧
    ∃ events, result = .ok (events, .Accepted authenticated)

/-- The token fact of a retained Server token: it comes from an authenticated Init, and in the exposed Accept from provider phase `none` with the challenge key it carries the atom word and the challenge ciphertext. -/
def TokFact (exposed : Bool) (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (packet : registration.InitPacket)
    (start : State n mlSource KemSK P) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) : Prop :=
  ∃ authenticated, Authenticates (n := n) crypto verify packet authenticated ∧
    (exposed = true → start.provider.2 = none →
      RegistrationRootInput.pqKey authenticated.registration.beacon_pq_public_key = publicKey →
      ready.reference.word = .atom ∧
        ready.agreement.pending.kem_ciphertext = PqxdhAcceptedRegistration.ciphertextArray challenge)

/-- Post-state facts of the World Accept callback relative to a start state: counter, owners and (outside the exposed Accept) an unset provider phase are kept; the live store is kept unless a handle is returned, and a returned handle is the store length and appends one token satisfying `TokFact`. -/
structure AccPost (exposed : Bool) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (packet : registration.InitPacket) (start : State n mlSource KemSK P)
    (y : RustM (Option Nat) × State n mlSource KemSK P) : Prop where
  parsed : y.2.parsedAccepts = start.parsedAccepts
  beacons : y.2.beacons = start.beacons
  provider : start.provider.2 = none → exposed = false → y.2.provider.2 = none
  kept : (∀ handle, y.1 ≠ .ok (some handle)) → y.2.front.sessions = start.front.sessions
  appended : ∀ handle, y.1 = .ok (some handle) → handle = start.front.sessions.length ∧
    ∃ ready, y.2.front.sessions = start.front.sessions ++ [some ready] ∧
      TokFact exposed publicKey challenge crypto verify packet start ready

/-- Driver-step frame: live store, counter and owners kept. -/
def DriverQuiet (s t : State n mlSource KemSK P) : Prop :=
  t.front = s.front ∧ t.parsedAccepts = s.parsedAccepts ∧ t.beacons = s.beacons

/-- Actual retention changes only the live store: a returned handle is the store length and appends the token. -/
theorem retained_sessions (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : State n mlSource KemSK P) (result : RustM (Option Nat) × State n mlSource KemSK P)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained ready).run before)) :
    result.2.parsedAccepts = before.parsedAccepts ∧ result.2.beacons = before.beacons ∧
      result.2.provider = before.provider ∧
      ((∀ handle, result.1 ≠ .ok (some handle)) → result.2.front.sessions = before.front.sessions) ∧
      (∀ handle, result.1 = .ok (some handle) →
        handle = before.front.sessions.length ∧ result.2.front.sessions = before.front.sessions ++ [some ready]) := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain at supported
  simp only [StateT.run] at supported
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain at supported
  cases consumed : RegistrationReplaySchedule.consume (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots ready) before.front.consumed with
  | ok pair =>
    rcases pair with ⟨_ | value, history⟩
    · simp only [consumed, mem_support_pure_iff] at supported
      subst supported
      exact ⟨rfl, rfl, rfl, fun _ => rfl, fun handle same => by cases same⟩
    · simp only [consumed, mem_support_pure_iff] at supported
      subst supported
      exact ⟨rfl, rfl, rfl, fun none => absurd rfl (none _), fun handle same => by cases same; exact ⟨rfl, rfl⟩⟩
  | fail error =>
    simp only [consumed, mem_support_pure_iff] at supported
    subst supported
    exact ⟨rfl, rfl, rfl, fun _ => rfl, fun handle same => by cases same⟩
  | div =>
    simp only [consumed, mem_support_pure_iff] at supported
    subst supported
    exact ⟨rfl, rfl, rfl, fun _ => rfl, fun handle same => by cases same⟩

/-- One driver query of the World Server agreement keeps the live store, counter and owners, and outside the exposed Accept an unset provider phase. -/
theorem driver_query_quiet (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (exposed : Bool) (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (t : State n mlSource KemSK P) (z)
    (hz : z ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac
      (serverOld exposed) query).run t)) :
    DriverQuiet t z.2 ∧ (t.provider.2 = none → exposed = false → z.2.provider.2 = none) := by
  rcases query with selected | query
  · rcases world_receive_shape source hmac selected t z hz with refused | ⟨output, received⟩
    · subst refused
      exact ⟨⟨rfl, rfl, rfl⟩, fun unset _ => unset⟩
    · subst received
      exact ⟨⟨rfl, rfl, rfl⟩, fun unset _ => unset⟩
  · change z ∈ support (((serverOld exposed) query).run t) at hz
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld, StateT.run, support_map] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    obtain ⟨parsed, beacons, phase⟩ := tail_quiet setup checks representation seed selected pairs publicKey challenge exposed
      query _ r (count_coins_support _ r hr)
    exact ⟨⟨rfl, parsed, beacons⟩, phase⟩

/-- Side-query frame: live store, counter, owners and provider kept. -/
def SideKeep (s t : State n mlSource KemSK P) : Prop :=
  t.front = s.front ∧ t.parsedAccepts = s.parsedAccepts ∧ t.beacons = s.beacons ∧ t.provider = s.provider

theorem accPost_keep (exposed : Bool) (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (packet : registration.InitPacket) (start middle : State n mlSource KemSK P)
    (y : RustM (Option Nat) × State n mlSource KemSK P) (keep : SideKeep start middle)
    (post : AccPost exposed publicKey challenge crypto verify packet middle y) :
    AccPost exposed publicKey challenge crypto verify packet start y := by
  obtain ⟨front, parsed, beacons, provider⟩ := keep
  refine ⟨post.parsed.trans parsed, post.beacons.trans beacons, fun unset quiet => post.provider (provider ▸ unset) quiet,
    fun none => (post.kept none).trans (by rw [front]), fun handle same => ?_⟩
  obtain ⟨length, ready, appended, authenticated, auth, atomic⟩ := post.appended handle same
  refine ⟨length.trans (by rw [front]), ready, appended.trans (by rw [front]), authenticated, auth,
    fun isExposed unset => atomic isExposed (provider ▸ unset)⟩

/-- Every Current side query other than the tick keeps the live store, counter, owners and provider. -/
theorem side_keep (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool)
    (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Request)
    (notTick : request ≠ .tick) (s : State n mlSource KemSK P) (z)
    (hz : z ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side crypto verify
      reserveRegistration request).run s)) : SideKeep s z.2 := by
  cases request
  case tick => exact absurd rfl notTick
  all_goals simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run,
    support_map, mem_support_pure_iff] at hz
  case view | pin =>
    subst hz
    exact ⟨rfl, rfl, rfl, rfl⟩
  case authenticate | reserve =>
    obtain ⟨r, -, rfl⟩ := hz
    exact ⟨rfl, rfl, rfl, rfl⟩

variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool)
    (exposed : Bool) (packet : registration.InitPacket)

local notation "accH" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler source hmac
  (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer (n := n) (mlSource := mlSource)
    (P := P) setup checks representation seed selected pairs publicKey challenge exposed) crypto verify reserveRegistration

theorem acc_pure_post {β : Type} (value : β) (s : State n mlSource KemSK P) :
    ∀ y ∈ support ((simulateQ accH (pure value :
      OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec β)).run s), y.1 = value ∧ y.2 = s := by
  intro y hy
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
  subst hy
  exact ⟨rfl, rfl⟩

theorem accPost_refl (s : State n mlSource KemSK P) (y : RustM (Option Nat) × State n mlSource KemSK P) (same : y.2 = s)
    (none : ∀ handle, y.1 ≠ .ok (some handle)) : AccPost exposed publicKey challenge crypto verify packet s y := by
  subst same
  exact ⟨rfl, rfl, fun unset _ => unset, fun _ => rfl, fun handle found => absurd found (none handle)⟩

/-- A side query other than the tick followed by a continuation with the Accept post-state facts. -/
theorem acc_boundary_then (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Request)
    (notTick : request ≠ .tick)
    (next : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range request →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec (RustM (Option Nat)))
    (s : State n mlSource KemSK P)
    (rest : ∀ r (middle : State n mlSource KemSK P), (r, middle) ∈ support
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side crypto verify reserveRegistration
        request).run s) →
      ∀ y ∈ support ((simulateQ accH (next r)).run middle), AccPost exposed publicKey challenge crypto verify packet middle y) :
    ∀ y ∈ support ((simulateQ accH (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary request >>=
      next)).run s), AccPost exposed publicKey challenge crypto verify packet s y := by
  intro y hy
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler] at hy
  obtain ⟨⟨r, middle⟩, called, hy⟩ := hy
  exact accPost_keep publicKey challenge exposed crypto verify packet s middle y
    (side_keep crypto verify reserveRegistration request notTick s _ called) (rest r middle called y hy)

/-- The Retain client under the World Accept handler for an authenticated Init: one driver run, then actual retention of a completed Server token. -/
theorem acc_retain_client (authenticated : registration.AuthenticatedInit)
    (auth : Authenticates (n := n) crypto verify packet authenticated) (control : pqxdh.ServerState)
    (s : State n mlSource KemSK P) :
    ∀ y ∈ support ((simulateQ accH (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control .Fresh authenticated))).run s),
      AccPost exposed publicKey challenge crypto verify packet s y := by
  intro y hy
  rw [← QueryImpl.simulateQ_compose] at hy
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hy
  obtain ⟨⟨outcome, middle⟩, driven, rest⟩ := hy
  rw [← QueryImpl.simulateQ_compose] at driven
  have lifted : (accH ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift) ∘ₛ
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift =
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac (serverOld exposed) := by
    funext query
    rcases query with query | query
    all_goals simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift, simulateQ_spec_query]
    all_goals rfl
  rw [lifted] at driven
  have quiet : DriverQuiet s middle ∧ (s.provider.2 = none → exposed = false → middle.provider.2 = none) :=
    simulateQ_run_preserves_inv_of_query _
      (fun t => DriverQuiet s t ∧ (s.provider.2 = none → exposed = false → t.provider.2 = none))
      (fun q t held z hz =>
        let step := driver_query_quiet setup checks representation seed selected pairs publicKey challenge source hmac
          exposed q t z hz
        ⟨⟨step.1.1.trans held.1.1, step.1.2.1.trans held.1.2.1, step.1.2.2.trans held.1.2.2⟩,
          fun unset isQuiet => step.2 (held.2 unset isQuiet) isQuiet⟩)
      _ s ⟨⟨rfl, rfl, rfl⟩, fun unset _ => unset⟩ _ driven
  obtain ⟨⟨front, parsed, beacons⟩, phase⟩ := quiet
  have atomic : exposed = true → s.provider.2 = none →
      RegistrationRootInput.pqKey authenticated.registration.beacon_pq_public_key = publicKey →
      ∀ final ready, outcome = .ok (.completed final (.server ready)) → ready.reference.word = .atom ∧
        ready.agreement.pending.kem_ciphertext = PqxdhAcceptedRegistration.ciphertextArray challenge := by
    intro isExposed unset matching final ready same
    subst isExposed
    exact server_drive_atom setup checks representation seed selected pairs publicKey challenge source hmac control
      authenticated matching s unset _ driven final ready same
  have settled : ∀ value : RustM (Option Nat), (∀ handle, value ≠ .ok (some handle)) →
      y ∈ support ((simulateQ (accH ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift)
        (pure value : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.Spec _)).run middle) →
      AccPost exposed publicKey challenge crypto verify packet s y := by
    intro value none hz
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst hz
    exact ⟨parsed, beacons, phase, fun _ => by rw [front], fun handle found => absurd found (none handle)⟩
  cases outcome with
  | ok value =>
    cases value with
    | native frame =>
      exact settled (.ok none) (fun _ same => by cases same) (by simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] using rest)
    | completed word completion =>
      cases completion with
      | server ready =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish, simulateQ_spec_query,
          QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift,
          RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler] at rest
        obtain ⟨parsed', beacons', provider', kept', appended'⟩ := retained_sessions ready middle y
          (count_coins_support _ y rest)
        refine ⟨parsed'.trans parsed, beacons'.trans beacons, fun unset isQuiet => by rw [provider']; exact phase unset isQuiet,
          fun none => (kept' none).trans (by rw [front]), fun handle same => ?_⟩
        obtain ⟨length, appended⟩ := appended' handle same
        refine ⟨length.trans (by rw [front]), ready, appended.trans (by rw [front]), authenticated, auth,
          fun isExposed unset matching => atomic isExposed unset matching word ready rfl⟩
      | rejected reason =>
        exact settled (.ok none) (fun _ same => by cases same) (by simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] using rest)
      | beacon ready =>
        exact settled (.ok none) (fun _ same => by cases same) (by simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] using rest)
  | fail error =>
    exact settled (.fail error) (fun _ same => by cases same) (by simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] using rest)
  | div =>
    exact settled .div (fun _ same => by cases same) (by simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] using rest)

theorem acc_begin (authenticated : registration.AuthenticatedInit)
    (auth : Authenticates (n := n) crypto verify packet authenticated) (s : State n mlSource KemSK P) :
    ∀ y ∈ support ((simulateQ accH (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin
      authenticated)).run s), AccPost exposed publicKey challenge crypto verify packet s y := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin
  refine acc_boundary_then setup checks representation seed selected pairs publicKey challenge source hmac crypto verify
    reserveRegistration exposed packet _ (by intro same; cases same) _ s ?_
  intro view middle _ y hy
  split at hy
  · obtain ⟨reply, state⟩ := acc_pure_post setup checks representation seed selected pairs publicKey challenge source hmac
      crypto verify reserveRegistration exposed _ middle y hy
    exact accPost_refl publicKey challenge crypto verify exposed packet middle y state (by rw [reply]; intro _ same; cases same)
  · exact acc_retain_client setup checks representation seed selected pairs publicKey challenge source hmac crypto verify
      reserveRegistration exposed packet authenticated auth _ middle y hy

theorem acc_after_authentication (authenticated : registration.AuthenticatedInit)
    (auth : Authenticates (n := n) crypto verify packet authenticated) (s : State n mlSource KemSK P) :
    ∀ y ∈ support ((simulateQ accH
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated)).run s),
      AccPost exposed publicKey challenge crypto verify packet s y := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication
  refine acc_boundary_then setup checks representation seed selected pairs publicKey challenge source hmac crypto verify
    reserveRegistration exposed packet _ (by intro same; cases same) _ s ?_
  intro view middle _ y hy
  split at hy
  · obtain ⟨reply, state⟩ := acc_pure_post setup checks representation seed selected pairs publicKey challenge source hmac
      crypto verify reserveRegistration exposed _ middle y hy
    exact accPost_refl publicKey challenge crypto verify exposed packet middle y state (by rw [reply]; intro _ same; cases same)
  · revert y hy
    refine acc_boundary_then setup checks representation seed selected pairs publicKey challenge source hmac crypto verify
      reserveRegistration exposed packet _ (by intro same; cases same) _ middle ?_
    intro admitted after _ y hy
    split at hy
    · exact acc_begin setup checks representation seed selected pairs publicKey challenge source hmac crypto verify
        reserveRegistration exposed packet authenticated auth after y hy
    · obtain ⟨reply, state⟩ := acc_pure_post setup checks representation seed selected pairs publicKey challenge source hmac
        crypto verify reserveRegistration exposed _ after y hy
      exact accPost_refl publicKey challenge crypto verify exposed packet after y state (by rw [reply]; intro _ same; cases same)

theorem acc_pure (value : RustM (Option Nat)) (none : ∀ handle, value ≠ .ok (some handle)) (s : State n mlSource KemSK P) :
    ∀ y ∈ support ((simulateQ accH (pure value :
      OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec (RustM (Option Nat)))).run s),
      AccPost exposed publicKey challenge crypto verify packet s y := by
  intro y hy
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
  subst hy
  exact ⟨rfl, rfl, fun unset _ => unset, fun _ => rfl, fun handle found => absurd found (none handle)⟩

theorem acc_after_pin (pin : RustM (core.option.Option session.ServerAuthenticationPin)) (s : State n mlSource KemSK P) :
    ∀ y ∈ support ((simulateQ accH
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet pin)).run s),
      AccPost exposed publicKey challenge crypto verify packet s y := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin
  split
  · refine acc_pure setup checks representation seed selected pairs publicKey challenge source hmac crypto verify
      reserveRegistration exposed packet _ ?_ s
    intro _ same
    cases same
  · refine acc_pure setup checks representation seed selected pairs publicKey challenge source hmac crypto verify
      reserveRegistration exposed packet _ ?_ s
    intro _ same
    cases same
  · refine acc_pure setup checks representation seed selected pairs publicKey challenge source hmac crypto verify
      reserveRegistration exposed packet _ ?_ s
    intro _ same
    cases same
  · rename_i stored
    refine acc_boundary_then setup checks representation seed selected pairs publicKey challenge source hmac crypto verify
      reserveRegistration exposed packet _ (by intro same; cases same) _ s ?_
    intro checked middle called
    split
    · refine acc_pure setup checks representation seed selected pairs publicKey challenge source hmac crypto verify
        reserveRegistration exposed packet _ ?_ middle
      intro _ same
      cases same
    · refine acc_pure setup checks representation seed selected pairs publicKey challenge source hmac crypto verify
        reserveRegistration exposed packet _ ?_ middle
      intro _ same
      cases same
    · rename_i events authenticated
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run, support_map] at called
      obtain ⟨result, sampled, same⟩ := called
      have reached : result = .ok (events, .Accepted authenticated) := congrArg Prod.fst same
      have auth : Authenticates (n := n) crypto verify packet authenticated := ⟨stored, result, sampled, events, reached⟩
      intro y hy
      exact acc_after_authentication setup checks representation seed selected pairs publicKey challenge source hmac crypto
        verify reserveRegistration exposed packet authenticated auth middle y hy
    · refine acc_pure setup checks representation seed selected pairs publicKey challenge source hmac crypto verify
        reserveRegistration exposed packet _ ?_ middle
      intro _ same
      cases same

/-- The tick followed by a continuation with the Accept post-state facts relative to the ticked state. -/
theorem acc_tick_then (next : Unit → OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec
      (RustM (Option Nat))) (s : State n mlSource KemSK P)
    (rest : ∀ y ∈ support ((simulateQ accH (next ())).run { s with parsedAccepts := s.parsedAccepts + 1 }),
      AccPost exposed publicKey challenge crypto verify packet { s with parsedAccepts := s.parsedAccepts + 1 } y) :
    ∀ y ∈ support ((simulateQ accH (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary .tick >>=
      next)).run s), AccPost exposed publicKey challenge crypto verify packet { s with parsedAccepts := s.parsedAccepts + 1 } y := by
  intro y hy
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler] at hy
  obtain ⟨⟨r, middle⟩, called, hy⟩ := hy
  change (r, middle) ∈ support (pure ((), { s with parsedAccepts := s.parsedAccepts + 1 }) : OracleComp _ _) at called
  rw [mem_support_pure_iff] at called
  rcases Prod.mk.inj called with ⟨-, rfl⟩
  exact rest y hy

/-- The complete World Accept callback: after the tick, counter, owners and (outside the exposed Accept) an unset provider phase are kept, the live store is kept unless a handle is returned, and a returned handle is the store length and appends one token satisfying `TokFact`. -/
theorem acc_accept (s : State n mlSource KemSK P) :
    ∀ y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept source hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer (n := n) (mlSource := mlSource)
        (P := P) setup checks representation seed selected pairs publicKey challenge exposed) crypto verify
      reserveRegistration packet).run s),
      AccPost exposed publicKey challenge crypto verify packet { s with parsedAccepts := s.parsedAccepts + 1 } y := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept
  refine acc_tick_then setup checks representation seed selected pairs publicKey challenge source hmac crypto verify
    reserveRegistration exposed packet _ s ?_
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept
  refine acc_boundary_then setup checks representation seed selected pairs publicKey challenge source hmac crypto verify
    reserveRegistration exposed packet _ (by intro same; cases same) _ _ ?_
  intro pin after _
  exact acc_after_pin setup checks representation seed selected pairs publicKey challenge source hmac crypto verify
    reserveRegistration exposed packet pin after

/-- Post-state facts of the World Accept callback with its reply projected to `Option Nat`, relative to the state before the tick. -/
structure AccMapped (exposed : Bool) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (packet : registration.InitPacket) (start : State n mlSource KemSK P)
    (r : Option Nat × State n mlSource KemSK P) : Prop where
  parsed : r.2.parsedAccepts = start.parsedAccepts + 1
  beacons : r.2.beacons = start.beacons
  provider : start.provider.2 = none → exposed = false → r.2.provider.2 = none
  kept : (∀ handle, r.1 ≠ some handle) → r.2.front.sessions = start.front.sessions
  appended : ∀ handle, r.1 = some handle → handle = start.front.sessions.length ∧
    ∃ ready, r.2.front.sessions = start.front.sessions ++ [some ready] ∧
      TokFact exposed publicKey challenge crypto verify packet start ready

theorem acc_mapped (s : State n mlSource KemSK P) :
    ∀ r ∈ support ((RegistrationNativeRawAdapter.resultOption <$>
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept source hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer (n := n) (mlSource := mlSource)
          (P := P) setup checks representation seed selected pairs publicKey challenge exposed) crypto verify
        reserveRegistration packet).run s), AccMapped exposed publicKey challenge crypto verify packet s r := by
  intro r hr
  rw [StateT.run_map, support_map] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  have post := acc_accept setup checks representation seed selected pairs publicKey challenge source hmac crypto verify
    reserveRegistration exposed packet s z hz
  have lift : ∀ handle, RegistrationNativeRawAdapter.resultOption z.1 = some handle → z.1 = .ok (some handle) := by
    intro handle same
    rcases z with ⟨reply, after⟩
    cases reply with
    | ok value => cases same; rfl
    | fail error => cases same
    | div => cases same
  refine ⟨post.parsed, post.beacons, post.provider, fun none => post.kept (fun handle same => none handle (by
    change RegistrationNativeRawAdapter.resultOption z.1 = some handle
    rw [same]; rfl)), fun handle same => ?_⟩
  obtain ⟨length, ready, appended, fact⟩ := post.appended handle (lift handle same)
  exact ⟨length, ready, appended, fact⟩

end Server

/-! ## Accept at the template and native levels -/

theorem message_size : CborSizing.maxMessageSize ≤ Usize.max := by
  cases System.Platform.numBits_eq with
  | inl bits => simp [CborSizing.maxMessageSize, Usize.max, Usize.numBits, UScalarTy.numBits, bits]
  | inr bits => simp [CborSizing.maxMessageSize, Usize.max, Usize.numBits, UScalarTy.numBits, bits]

/-- Weakening a postcondition on a support set (used so that unification runs against the goal). -/
theorem post_weaken {α : Type} (support' : Set α) (post post' : α → Prop) (holds : ∀ r ∈ support', post r)
    (weaken : ∀ r, post r → post' r) : ∀ r ∈ support', post' r :=
  fun r mem => weaken r (holds r mem)

section Template
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
variable {n : Nat} {E ι P KemSK : Type} {mlSource : RegistrationNativeMldsa.Source} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- The World Accept family callback: a raw Init that does not parse is refused without any state change, otherwise the World Accept facts hold. -/
theorem family_accept (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (raw : Slice U8) (e : State n mlSource KemSK P) :
    ∀ r ∈ support ((family setup checks representation created selected pairs publicKey challenge writer credential view
      failure allocation reserveRegistration reservePeer erased helper (slotOf false) exposed
      (.inl (.inr (.accept raw)))).run e),
      (RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) = none ∧
          r = (none, e)) ∨
        ∃ packet, RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) =
          some packet ∧ AccMapped exposed publicKey challenge setup.source.crypto mlSource.verify packet e r := by
  simp only [family]
  split
  · rename_i none
    intro r hr
    rw [StateT.run_pure, mem_support_pure_iff] at hr
    exact .inl ⟨none, hr⟩
  · rename_i packet found
    exact post_weaken _ _ _ (acc_mapped setup checks representation _ selected pairs publicKey challenge setup.source
      setup.hmac setup.source.crypto mlSource.verify reserveRegistration _ packet e) (fun r post => .inr ⟨packet, found, post⟩)

/-- The decorated template Accept: the log is kept; a raw Init that does not parse is refused without any state change, otherwise the World Accept facts hold in the mode of the template ordinal. -/
theorem template_accept (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (selectedAccept ordinal : Nat) (raw : Slice U8)
    (s : State n mlSource KemSK P × Log n) :
    ∀ y ∈ support ((ghostTemplate setup checks representation created selected pairs publicKey challenge writer credential
      view failure allocation reserveRegistration reservePeer erased helper selectedAccept
      (.inl (ordinal, .inl (.inr (.accept raw))))).run s),
      y.2.2 = s.2 ∧
        ((RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) = none ∧
            y.1 = none ∧ y.2.1 = s.1) ∨
          ∃ packet, RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) =
            some packet ∧ AccMapped (decide (ordinal = selectedAccept)) publicKey challenge setup.source.crypto mlSource.verify packet
              s.1 (y.1, y.2.1)) := by
  intro y hy
  change y ∈ support ((tap (templateService setup checks representation created selected pairs publicKey challenge writer
    credential view failure allocation reserveRegistration reservePeer erased helper (slotOf false) selectedAccept
    (.inl (ordinal, .inl (.inr (.accept raw))))) (fun _ _ log => log)).run s) at hy
  obtain ⟨r, hr, rfl⟩ := tap_support _ _ s y hy
  refine ⟨rfl, ?_⟩
  rcases family_accept setup checks representation writer credential view failure allocation reserveRegistration reservePeer
    erased helper created selected pairs publicKey challenge (decide (ordinal = selectedAccept)) raw s.1 r hr with
    ⟨none, same⟩ | ⟨packet, found, post⟩
  · subst same
    exact .inl ⟨none, rfl, rfl⟩
  · exact .inr ⟨packet, found, post⟩

/-- Native-level summary of a decorated Accept query (any World): the log is kept; a raw Init that does not parse on the canonical concrete wire leaves the entry state unchanged and replies `none`; otherwise the World Accept facts hold, in the exposed mode exactly when the parsed-Accept counter before the query equals `selectedAccept`. -/
theorem native_accept {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserve : Nat → StateT (EA n mlSource KemSK P × Log n) ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp)) (raw : Pqxdh.Bytes)
    (x : (EA n mlSource KemSK P × Log n) × W) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) reserve world
      (.inr (.accept raw))).run x)) :
    y.2.1.2 = x.1.2 ∧
      ((RegistrationNativeWire.readInit (RegistrationNativePlatformOrdinaryExperiment.canonicalWire
          RegistrationNativeConcreteCodec.wire) raw = none ∧ y.1 = none ∧ y.2.1.1.entry = x.1.1.entry) ∨
        ∃ packet, RegistrationNativeWire.readInit (RegistrationNativePlatformOrdinaryExperiment.canonicalWire
          RegistrationNativeConcreteCodec.wire) raw = some packet ∧
          AccMapped (decide (x.1.1.entry.parsedAccepts = selectedAccept)) prepared.publicKey prepared.challenge
            setup.source.crypto mlSource.verify packet x.1.1.entry (y.1, y.2.1.1.entry)) := by
  have bare := native_bare _ _ world _ x y hy
  simp only [RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativeEntropyWorld.native,
    RegistrationNativePlatformGatedNativeEntropy.post, bind_pure, RegistrationNativeEntropyWorld.environmentStep,
    StateT.run] at bare
  have stepped := support_simulate_subset _ _ bare
  change (y.1, y.2.1) ∈ support ((simulateQ (ghostAnnotated setup checks representation writer credential view failure
    allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr (.accept raw)))).run x.1) at stepped
  simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower] at stepped
  split at stepped
  · rename_i fits
    simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at stepped
    obtain ⟨r, hr, reply, entry, log, -, -⟩ := annotated_support setup checks representation writer credential view failure
      allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared _ x.1 _ stepped
    obtain ⟨kept, result⟩ := template_accept setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper _ _ _ _ _ _ _ _ _ r hr
    have readable : RegistrationNativeWire.readInit (RegistrationNativePlatformOrdinaryExperiment.canonicalWire
        RegistrationNativeConcreteCodec.wire) raw = RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire
          (TranscriptAuthParts.absSlice (RegistrationNativePlatformPublicAdapterSendRepresentability.slice raw fits)) := by
      rw [RegistrationNativePlatformPublicAdapterSendRepresentability.slice_bytes]
      rfl
    refine ⟨log.trans kept, ?_⟩
    rw [readable]
    simp only at reply entry
    rw [reply, entry]
    exact result
  · rename_i oversized
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at stepped
    refine ⟨congrArg (fun z => z.2.2) stepped, .inl ⟨RegistrationNativeWire.read_init_oversized _ _
      (lt_of_le_of_lt message_size (Nat.lt_of_not_le oversized)), congrArg Prod.fst stepped,
      congrArg (fun z => z.2.1.entry) stepped⟩⟩

end Template

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ref_drive_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ref_drive_rejected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ref_drive_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ref_drive_tail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.tail_other_provider' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.tail_other_provider

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.server_other_provider' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.server_other_provider

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.server_encap_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.server_encap_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.bare_of_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.bare_of_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.server_drive_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.server_drive_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.early_pool_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.early_pool_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.tail_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.tail_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Authenticates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Authenticates

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.TokFact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.TokFact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.AccPost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.AccPost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.DriverQuiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.DriverQuiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.retained_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.retained_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.driver_query_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.driver_query_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.SideKeep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.SideKeep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.accPost_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.accPost_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.side_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.side_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_pure_post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_pure_post

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.accPost_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.accPost_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_boundary_then' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_boundary_then

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_retain_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_retain_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_begin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_begin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_after_authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_after_authentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_after_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_after_pin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_tick_then' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_tick_then

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.AccMapped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.AccMapped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_mapped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_mapped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.message_size' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.message_size

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.post_weaken' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.post_weaken

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.family_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.family_accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.template_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.template_accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_accept
