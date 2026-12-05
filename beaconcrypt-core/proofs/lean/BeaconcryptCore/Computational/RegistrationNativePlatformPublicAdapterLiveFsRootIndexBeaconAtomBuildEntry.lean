-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordAtomEntry
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuildTail
/-! Actual selected Server agreement callbacks retain the first matching encapsulation ciphertext through complete admitted entries and replay checks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK P E Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "WordState" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec
  (n := n) (source := source) (E := E) (KemSK := KemSK)

variable [primitives : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
local notation "nativeAmbient" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService
  setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)


local notation "ModelState" => WordState × Cache
variable (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
  setup nativeAmbient selected pairs publicKey challenge candidate root true





omit primitives in
private theorem rejected_drive (fuel : Nat) (reason : core.option.Option pqxdh.BeaconAborted)
    (word : RegistrationNativeSecretWord.Word) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel ⟨.Rejected reason, word⟩ =
      pure (.ok ⟨.Rejected reason, word⟩) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    simpa only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, pure_bind,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith] using ih


local notation "agreementService" => fun query => simulateQ modelService
  (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks query)

/-- A successful actual Server driver at its first matching encapsulation keeps its exact reserved ciphertext through its same completion. -/
theorem server_driver_ciphertext (state : agreement.AgreementState) (control : pqxdh.ServerState)
    (status : pqxdh.RegistrationStatus) (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (word resultWord : RegistrationNativeSecretWord.Word) (completed : agreement.ServerAgreement)
    (before after : ModelState) (unused : before.1.2.1.2 = none)
    (matching : RegistrationRootInput.pqKey registration.beacon_pq_public_key = publicKey)
    (called : (.ok ⟨.ServerComplete completed, resultWord⟩, after) ∈ support ((simulateQ agreementService
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive 9
        ⟨.GenerateEphemeral ⟨{ state with input := .Server control status registration binding }⟩, word⟩)).run before)) :
    completed.pending.kem_ciphertext = PqxdhAcceptedRegistration.ciphertextArray challenge := by
  rw [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive] at called
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨⟨firstResult, middle⟩, firstSource, rest⟩ := called
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, agreement.EphemeralPending.role,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith, simulateQ_bind, simulateQ_spec_query,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at firstSource
  obtain ⟨⟨generated, first⟩, generateSource, firstEq⟩ := firstSource
  have firstUnused : first.1.2.1.2 = none :=
    (agreement_generate_phase setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
      .ServerEphemeral word before (generated, first) generateSource).trans unused
  rcases Prod.mk.inj firstEq with ⟨rfl, rfl⟩
  cases generated with
  | none =>
    change (.ok ⟨.ServerComplete completed, resultWord⟩, after) ∈ support
      ((simulateQ agreementService (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive 8
        ⟨.Rejected .None, word⟩)).run middle) at rest
    simp [rejected_drive, simulateQ_pure, StateT.run_pure] at rest
  | some ephemeral =>
    let encapState : agreement.AgreementState :=
      { RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem
          { state with input := .Server control status registration binding }
          RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with ephemeral_public_key := ephemeral }
    change (.ok ⟨.ServerComplete completed, resultWord⟩, after) ∈ support
      ((simulateQ agreementService (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive 8
        ⟨.Encapsulate ⟨encapState⟩, word⟩)).run middle) at rest
    rw [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive] at rest
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at rest
    obtain ⟨⟨encapResult, second⟩, encapSource, tailSource⟩ := rest
    simp only [encapState, RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem, bind_tc_ok,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, agreement.EncapsulationPending.public_key,
      pqxdh.VerifiedInitKex.impl.beacon_pq_public_key, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at encapSource
    obtain ⟨⟨encapsulated, inside⟩, getterSource, encapFinish⟩ := encapSource
    cases encapsulated with
    | none =>
      change (encapResult, second) ∈ support (pure (.ok ⟨.Rejected .None, word⟩, inside)) at encapFinish
      rcases Prod.mk.inj ((mem_support_pure_iff _ _).mp encapFinish) with ⟨rfl, rfl⟩
      change (.ok ⟨.ServerComplete completed, resultWord⟩, after) ∈ support
        ((simulateQ agreementService (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive 7
          ⟨.Rejected .None, word⟩)).run second) at tailSource
      simp [rejected_drive, simulateQ_pure, StateT.run_pure] at tailSource
    | some pair =>
      have selectedCiphertext := (agreement_encap_atom setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
        registration.beacon_pq_public_key word pair.2 pair.1 middle inside firstUnused matching getterSource).2
      let tailState : agreement.AgreementState :=
        { RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem encapState
            RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with
          kem_ciphertext := pair.1, kem := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ }
      change (encapResult, second) ∈ support (pure (.ok ⟨.ConvertPublic ⟨tailState⟩, pair.2⟩, inside)) at encapFinish
      rcases Prod.mk.inj ((mem_support_pure_iff _ _).mp encapFinish) with ⟨rfl, rfl⟩
      exact (server_tail_source_ciphertext agreementService tailState control status registration binding
        pair.2 resultWord 7 completed second after tailSource).trans selectedCiphertext


/-- The actual fresh Server entry supplies its own extracted initial state and carries the matching first getter ciphertext to completion. -/
theorem server_entry_ciphertext (control : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit)
    (resultWord : RegistrationNativeSecretWord.Word) (completed : agreement.ServerAgreement)
    (before after : ModelState) (unused : before.1.2.1.2 = none)
    (matching : RegistrationRootInput.pqKey authenticated.registration.beacon_pq_public_key = publicKey)
    (called : (.ok ⟨.ServerComplete completed, resultWord⟩, after) ∈ support ((simulateQ agreementService
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control .Fresh authenticated)).run before)) :
    completed.pending.kem_ciphertext = PqxdhAcceptedRegistration.ciphertextArray challenge := by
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
  change (.ok ⟨.ServerComplete completed, resultWord⟩, after) ∈ support ((simulateQ agreementService
    (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive 9
      ⟨.GenerateEphemeral ⟨initialState⟩, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩)).run before) at called
  exact server_driver_ciphertext setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
    initialState control .Fresh authenticated.registration authenticated.binding
    RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial resultWord completed before after unused matching called


/-- The actual replay-checking begin callback retains the matching entry ciphertext at its same Server completion. -/
theorem begin_ciphertext (authenticated : registration.AuthenticatedInit)
    (resultWord : RegistrationNativeSecretWord.Word) (completed : agreement.ServerAgreement)
    (before after : ModelState) (unused : before.1.2.1.2 = none)
    (matching : RegistrationRootInput.pqKey authenticated.registration.beacon_pq_public_key = publicKey)
    (called : (.ok ⟨.ServerComplete completed, resultWord⟩, after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated)).run before)) :
    completed.pending.kem_ciphertext = PqxdhAcceptedRegistration.ciphertextArray challenge := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.begin,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨opened, getSource, continued⟩ := called
  have nextUnused : opened.2.1.2.1.2 = none :=
    (model_source_query_phase setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
      (.inl (.inl .get)) (by simp [RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.Getter]) before opened getSource).trans unused
  split_ifs at continued with replayed
  · simp [simulateQ_pure, StateT.run_pure] at continued
  · rw [← QueryImpl.simulateQ_compose] at continued
    exact server_entry_ciphertext setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
      opened.1.server.control authenticated resultWord completed opened.2 after nextUnused matching continued

#guard_full_output_values server_driver_ciphertext includes [
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.agreement_encap_atom,
  server_tail_source_ciphertext]
#guard_full_output_values server_entry_ciphertext includes [server_driver_ciphertext]
#guard_full_output_values begin_ciphertext includes [server_entry_ciphertext,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.model_source_query_phase]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.server_driver_ciphertext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.server_driver_ciphertext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.server_entry_ciphertext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.server_entry_ciphertext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.begin_ciphertext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.begin_ciphertext
