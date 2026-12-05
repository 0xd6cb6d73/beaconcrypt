-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordLedgerWindow
/-! After the actual Server encapsulation, the source agreement tail cannot issue a second KEM operation or replace its private Word. The proof follows the extracted role-specific phase transitions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame)
local notation "wordAdvance" => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance
local notation "wordContinue" => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith

private def ServerInput : agreement.AgreementInput → Prop
  | .Server _ _ _ _ => True
  | .Beacon _ _ _ _ => False

private def AtomTail : agreement.AgreementEffect → Prop
  | .ConvertPublic pending => ServerInput pending.state.input
  | .ConvertSecret pending => ServerInput pending.state.input
  | .Dh _ | .RootKdf _ | .Rejected _ | .ServerComplete _ | .BeaconComplete _ => True
  | _ => False

private theorem tail_bind {A : Type} (work : RustM A) (next : A → RustM agreement.AgreementEffect)
    (final : agreement.AgreementEffect)
    (each : ∀ value effect, next value = .ok effect → AtomTail effect)
    (finished : (work >>= next) = .ok final) : AtomTail final := by
  cases work with
  | ok value => exact each value final finished
  | fail error => cases finished
  | div => cases finished

private theorem finish_tail (state : agreement.AgreementState) (final : agreement.AgreementEffect)
    (finished : agreement.finish_dh state = .ok final) : AtomTail final := by
  simp only [agreement.finish_dh, ratchet.RatchetChain.as_bytes, bind_tc_ok] at finished
  cases input : state.input
  all_goals simp only [input, session.RegistrationBinding.impl.server_pin, session.ServerAuthenticationPin.impl.binding,
    pqxdh.beacon_abort_init, bind_tc_ok] at finished
  all_goals apply tail_bind _ _ final ?_ finished
  all_goals rintro (value | value) effect same <;> cases same <;> trivial


private theorem dh_tail (pending : agreement.DhPending)
    (reply : core.option.Option (Array Std.U8 32#usize)) (effect : agreement.AgreementEffect)
    (resumed : pending.resume reply = .ok effect) : AtomTail effect := by
  cases reply with
  | none =>
    simp only [agreement.DhPending.resume, BeaconcryptCore.Refinement.KeyAgreement.rejection_refines] at resumed
    cases resumed
    trivial
  | some value =>
    cases position : pending.position
    all_goals simp only [agreement.DhPending.resume, position, ratchet.RatchetChain.from_bytes, bind_tc_ok] at resumed
    all_goals first
      | exact finish_tail _ effect resumed
      | cases resumed; trivial


private theorem advance_tail (word : RegistrationNativeSecretWord.Word) (result : RustM agreement.AgreementEffect)
    (final : Frame) (each : ∀ effect, result = .ok effect → AtomTail effect)
    (same : wordAdvance word result = .ok final) : AtomTail final.skeleton ∧ final.word = word := by
  cases result with
  | fail error => cases same
  | div => cases same
  | ok effect => cases same; exact ⟨each effect rfl, rfl⟩


private theorem single_tail {Q : Type} (request : RustM Q)
    (query : Q → RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Request)
    (resume : (selected : Q) → RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range (query selected) →
      RustM agreement.AgreementEffect)
    (word : RegistrationNativeSecretWord.Word) (final : Frame)
    (each : ∀ selected reply effect, resume selected reply = .ok effect → AtomTail effect)
    (supported : .ok final ∈ support (wordContinue request (fun selected => do
      let reply ← (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.query (query selected) :
        OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec _)
      pure (wordAdvance word (resume selected reply))))) :
    AtomTail final.skeleton ∧ final.word = word := by
  cases request with
  | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith] at supported
  | div => simp [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith] at supported
  | ok selected =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith, mem_support_bind_iff] at supported
    exact let ⟨reply, _queried, returned⟩ := supported
      advance_tail word (resume selected reply) final (each selected reply)
        ((mem_support_pure_iff _ _).mp returned).symm


private theorem root_tail (pending : agreement.RootKdfPending)
    (reply : core.option.Option (Array Std.U8 32#usize)) (effect : agreement.AgreementEffect)
    (resumed : pending.resume reply = .ok effect) : AtomTail effect := by
  cases reply with
  | none =>
    rw [BeaconcryptCore.Refinement.KeyAgreement.root_failure_refines] at resumed
    cases candidate : pending.candidate <;> simp only [candidate] at resumed <;> cases resumed <;> trivial
  | some value =>
    rw [BeaconcryptCore.Refinement.KeyAgreement.root_success_refines] at resumed
    cases candidate : pending.candidate <;> simp only [candidate] at resumed <;> cases resumed <;> trivial


private theorem public_tail (state : agreement.AgreementState)
    (reply : core.option.Option (Array Std.U8 32#usize)) (effect : agreement.AgreementEffect)
    (prior : ServerInput state.input)
    (resumed : agreement.PublicConversionPending.resume ⟨state⟩ reply = .ok effect) : AtomTail effect := by
  cases reply <;> simp_all [agreement.PublicConversionPending.resume,
    BeaconcryptCore.Refinement.KeyAgreement.rejection_refines, AtomTail]
  all_goals subst effect; first | assumption | trivial


private theorem secret_tail (state : agreement.AgreementState) (reply : Bool)
    (effect : agreement.AgreementEffect) (prior : ServerInput state.input)
    (resumed : agreement.SecretConversionPending.resume ⟨state⟩ reply = .ok effect) : AtomTail effect := by
  cases input : state.input <;> cases reply <;> simp_all [agreement.SecretConversionPending.resume,
    BeaconcryptCore.Refinement.KeyAgreement.rejection_refines, ServerInput, AtomTail]
  all_goals subst effect; trivial


private theorem step_tail (initial final : Frame) (prior : AtomTail initial.skeleton)
    (supported : .ok final ∈ support (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step initial)) :
    AtomTail final.skeleton ∧ final.word = initial.word := by
  rcases initial with ⟨skeleton, word⟩
  cases skeleton with
  | Dh original =>
    let pending : agreement.DhPending :=
      ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem original.state
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, original.position⟩
    exact single_tail pending.request (fun request => (.dh request, word)) (fun _ => pending.resume) word final
      (fun _ reply effect same => dh_tail pending reply effect same) supported
  | RootKdf original =>
    let pending := RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending original
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
    exact single_tail pending.request (fun request => (.root request, word)) (fun _ => pending.resume) word final
      (fun _ reply effect same => root_tail pending reply effect same) supported
  | ConvertPublic original =>
    let pending : agreement.PublicConversionPending :=
      ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem original.state
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
    exact single_tail pending.public_key (fun request => (.convertPublic request, word)) (fun _ => pending.resume) word final
      (fun _ reply effect same => public_tail pending.state reply effect prior same) supported
  | ConvertSecret original =>
    let pending : agreement.SecretConversionPending :=
      ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem original.state
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
    exact single_tail pending.secret_role (fun request => (.convertSecret request, word)) (fun _ => pending.resume) word final
      (fun _ reply effect same => secret_tail pending.state reply effect prior same) supported
  | GenerateEphemeral _ | Encapsulate _ | Decapsulate _ => exact False.elim prior
  | Rejected _ | ServerComplete _ | BeaconComplete _ =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, mem_support_pure_iff] at supported
    cases supported
    exact ⟨True.intro, rfl⟩


private theorem drive_tail (fuel : Nat) (initial final : Frame) (prior : AtomTail initial.skeleton)
    (supported : .ok final ∈ support (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel initial)) :
    AtomTail final.skeleton ∧ final.word = initial.word := by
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
      exact let first := step_tail initial next prior called
        let later := ih next final first.1 rest
        ⟨later.1, later.2.trans first.2⟩


/-- The literal post-encapsulation Server tail preserves its exact opaque Word on every supported successful driver result. -/
theorem server_tail_word (state : agreement.AgreementState) (control : pqxdh.ServerState)
    (status : pqxdh.RegistrationStatus) (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (word : RegistrationNativeSecretWord.Word) (fuel : Nat) (final : Frame)
    (supported : .ok final ∈ support (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel
      ⟨.ConvertPublic ⟨{ state with input := .Server control status registration binding }⟩, word⟩)) :
    final.word = word :=
  (drive_tail fuel ⟨.ConvertPublic ⟨{ state with input := .Server control status registration binding }⟩, word⟩
    final True.intro supported).2

/-- Interpreting that same actual tail under arbitrary replies and private state cannot change its Word. -/
theorem server_tail_source {S : Type}
    (service : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec (StateT S ProbComp))
    (state : agreement.AgreementState) (control : pqxdh.ServerState)
    (status : pqxdh.RegistrationStatus) (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (word : RegistrationNativeSecretWord.Word) (fuel : Nat) (final : Frame) (before after : S)
    (supported : (.ok final, after) ∈ support ((simulateQ service
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel
        ⟨.ConvertPublic ⟨{ state with input := .Server control status registration binding }⟩, word⟩)).run before)) :
    final.word = word := by
  apply server_tail_word state control status registration binding word fuel final
  apply OracleComp.support_simulateQ_run'_subset service _ before
  rw [StateT.run'_eq, support_map]
  exact ⟨(.ok final, after), supported, rfl⟩

#guard_full_output_values server_tail_word includes [
  BeaconcryptCore.Refinement.KeyAgreement.root_success_refines,
  BeaconcryptCore.Refinement.KeyAgreement.root_failure_refines]
#guard_full_output_values server_tail_source includes [server_tail_word]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step includes [
  agreement.PublicConversionPending.resume, agreement.SecretConversionPending.resume,
  agreement.DhPending.resume, RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.server_tail_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.server_tail_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.server_tail_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.server_tail_source
