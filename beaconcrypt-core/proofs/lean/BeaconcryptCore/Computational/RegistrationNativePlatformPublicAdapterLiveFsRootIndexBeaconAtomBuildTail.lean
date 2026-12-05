-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordLedgerWindow
/-! The actual post-encapsulation Server tail retains the public KEM ciphertext through its source continuations, including rejection paths and root-input erasure. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame)
local notation "wordAdvance" => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance
local notation "wordContinue" => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith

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

private def AtomTail (ciphertext : Array Std.U8 1088#usize) : agreement.AgreementEffect → Prop
  | .ConvertPublic pending => ServerInput pending.state.input ∧ pending.state.kem_ciphertext = ciphertext
  | .ConvertSecret pending => ServerInput pending.state.input ∧ pending.state.kem_ciphertext = ciphertext
  | .Dh pending => StateCt ciphertext pending.state
  | .RootKdf pending => CandidateCt ciphertext pending.candidate
  | .Rejected _ | .BeaconComplete _ => True
  | .ServerComplete completed => completed.pending.kem_ciphertext = ciphertext
  | _ => False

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


private theorem drive_tail (fuel : Nat) (initial final : Frame) (prior : AtomTail ciphertext initial.skeleton)
    (supported : .ok final ∈ support (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel initial)) :
    AtomTail ciphertext final.skeleton ∧ final.word = initial.word := by
  induction fuel generalizing initial final with
  | zero =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive, mem_support_pure_iff] at supported
    cases supported
    exact ⟨prior, rfl⟩
  | succ fuel ih =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive, mem_support_bind_iff] at supported
    obtain ⟨next, called, rest⟩ := supported
    cases next with
    | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith] at rest
    | div => simp [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith] at rest
    | ok next =>
      exact let first := step_tail ciphertext initial next prior called
        let later := ih next final first.1 rest
        ⟨later.1, later.2.trans first.2⟩


/-- A successful actual Server tail retains its own public KEM ciphertext through every remaining source phase. -/
theorem server_tail_ciphertext (state : agreement.AgreementState) (control : pqxdh.ServerState)
    (status : pqxdh.RegistrationStatus) (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (word resultWord : RegistrationNativeSecretWord.Word) (fuel : Nat) (completed : agreement.ServerAgreement)
    (supported : .ok ⟨.ServerComplete completed, resultWord⟩ ∈ support
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel
        ⟨.ConvertPublic ⟨{ state with input := .Server control status registration binding }⟩, word⟩)) :
    completed.pending.kem_ciphertext = state.kem_ciphertext :=
  (drive_tail state.kem_ciphertext fuel
    ⟨.ConvertPublic ⟨{ state with input := .Server control status registration binding }⟩, word⟩
    ⟨.ServerComplete completed, resultWord⟩ ⟨True.intro, rfl⟩ supported).1

/-- Arbitrary interpreted replies and backend poststates preserve the same actual completion ciphertext. -/
theorem server_tail_source_ciphertext {S : Type}
    (service : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec (StateT S ProbComp))
    (state : agreement.AgreementState) (control : pqxdh.ServerState)
    (status : pqxdh.RegistrationStatus) (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (word resultWord : RegistrationNativeSecretWord.Word) (fuel : Nat) (completed : agreement.ServerAgreement)
    (before after : S)
    (supported : (.ok ⟨.ServerComplete completed, resultWord⟩, after) ∈ support ((simulateQ service
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel
        ⟨.ConvertPublic ⟨{ state with input := .Server control status registration binding }⟩, word⟩)).run before)) :
    completed.pending.kem_ciphertext = state.kem_ciphertext := by
  apply server_tail_ciphertext state control status registration binding word resultWord fuel completed
  apply OracleComp.support_simulateQ_run'_subset service _ before
  rw [StateT.run'_eq, support_map]
  exact ⟨(.ok ⟨.ServerComplete completed, resultWord⟩, after), supported, rfl⟩

#guard_full_output_values server_tail_ciphertext includes [
  BeaconcryptCore.Refinement.KeyAgreement.root_success_refines,
  BeaconcryptCore.Refinement.KeyAgreement.root_failure_refines,
  agreement.finish_dh]
#guard_full_output_values server_tail_source_ciphertext includes [server_tail_ciphertext]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.server_tail_ciphertext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.server_tail_ciphertext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.server_tail_source_ciphertext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.server_tail_source_ciphertext
