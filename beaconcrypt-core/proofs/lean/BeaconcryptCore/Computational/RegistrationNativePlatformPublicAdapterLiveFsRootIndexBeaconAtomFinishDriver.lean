-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishGetter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishTail
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishKeys
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomLink
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement
/-! Successful concrete Beacon agreement execution carries the installed reserved atom through its DH and root tail. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK P E Cache Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp)) (exposed : Bool)
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed

private theorem rejected_drive (fuel : Nat) (reason : core.option.Option pqxdh.BeaconAborted) (word : Word) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel ⟨.Rejected reason, word⟩ =
      pure (.ok ⟨.Rejected reason, word⟩) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    simpa only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, pure_bind,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith] using ih

theorem driver_atom (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (state : agreement.AgreementState)
    (control : pqxdh.BeaconInitSent) (binding : session.CompletedRegistrationBinding)
    (response : agreement.ResponsePublic) (application : Slice U8) (marker resultWord : Word)
    (handle : owner.kemHandle = selected) (target : PqxdhPhase2InputBytes.ciphertext response.kem_cipher_text = challenge)
    (completed : agreement.BeaconAgreement)
    (environment finalEnv : RegistrationWorldAgreementCompiler.EnvState Auxiliary) (before after : ModelState)
    (pair : MlKem768PublicKey × KemSK) (present : before.1.2.1.1.keys[selected]? = some pair)
    (called : ((.ok (⟨.BeaconComplete completed, resultWord⟩ : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame), finalEnv), after) ∈
      support ((simulateQ modelService
        ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime)
          (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive 9
            ⟨.ConvertPublic ⟨{state with input := .Beacon control binding response application}⟩, marker⟩)).run environment)).run before)) :
    resultWord = .atom := by
  rw [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive] at called
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨⟨⟨firstResult, firstEnv⟩, middle⟩, firstSource, rest⟩ := called
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step,
    RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem,
    agreement.PublicConversionPending.public_key,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith,
    simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff] at firstSource
  obtain ⟨⟨⟨converted, nextEnv⟩, next⟩, conversion, firstEq⟩ := firstSource
  have firstKeys := agreement_keys setup ambient selected pairs publicKey challenge candidate root exposed owner oneTime
    (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.query (.convertPublic response.identity_key, marker))
    environment nextEnv before next converted (by simpa only [simulateQ_spec_query] using conversion)
  cases firstEq
  cases converted with
  | none =>
    change ((.ok (⟨.BeaconComplete completed, resultWord⟩ : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame), finalEnv), after) ∈
      support ((simulateQ modelService
        ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime)
          (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive 8 ⟨.Rejected (.Some ⟨control.expected_server_binding.identity_key_id⟩), marker⟩)).run nextEnv)).run next) at rest
    simp [rejected_drive, simulateQ_pure, StateT.run_pure] at rest
  | some converted =>
    let secretState : agreement.AgreementState :=
      { RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem
          { state with input := .Beacon control binding response application }
          RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with remote_identity := converted }
    change ((.ok (⟨.BeaconComplete completed, resultWord⟩ : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame), finalEnv), after) ∈
      support ((simulateQ modelService
        ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime)
          (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive 8 ⟨.ConvertSecret ⟨secretState⟩, marker⟩)).run nextEnv)).run next) at rest
    rw [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive] at rest
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at rest
    obtain ⟨⟨⟨secondResult, secondEnv⟩, second⟩, secondSource, final⟩ := rest
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith,
      agreement.SecretConversionPending.secret_role,
      simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, mem_support_pure_iff] at secondSource
    obtain ⟨⟨⟨accepted, secretEnv⟩, secretNext⟩, secretCall, secondEq⟩ := secondSource
    have secretKeys := agreement_keys setup ambient selected pairs publicKey challenge candidate root exposed owner oneTime
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.query (.convertSecret .LocalIdentity, marker))
      nextEnv secretEnv next secretNext accepted (by simpa only [simulateQ_spec_query] using secretCall)
    cases secondEq
    cases accepted with
    | false =>
      change ((.ok (⟨.BeaconComplete completed, resultWord⟩ : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame), finalEnv), after) ∈
        support ((simulateQ modelService
          ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime)
            (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive 7 ⟨.Rejected (.Some ⟨control.expected_server_binding.identity_key_id⟩), marker⟩)).run secretEnv)).run secretNext) at final
      simp [rejected_drive, simulateQ_pure, StateT.run_pure] at final
    | true =>
      change ((.ok (⟨.BeaconComplete completed, resultWord⟩ : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame), finalEnv), after) ∈
        support ((simulateQ modelService
          ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime)
            (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive 7
              ⟨.Decapsulate ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem secretState RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩, marker⟩)).run secretEnv)).run secretNext) at final
      rw [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive] at final
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at final
      obtain ⟨⟨⟨thirdResult, thirdEnv⟩, third⟩, thirdSource, tailSource⟩ := final
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step,
        RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem,
        agreement.DecapsulationPending.ciphertext, secretState,
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith,
        simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at thirdSource
      obtain ⟨⟨⟨decapped, decapEnv⟩, decapNext⟩, decapCall, pureResult⟩ := thirdSource
      have selectedRow : secretNext.1.2.1.1.keys[selected]? = some pair := by
        rw [secretKeys, firstKeys]
        exact present
      have atom := agreement_decap_atom setup ambient selected pairs publicKey challenge candidate root exposed
        owner oneTime response.kem_cipher_text marker handle target secretEnv decapEnv secretNext decapNext pair selectedRow decapped decapCall
      cases atom
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at pureResult
      cases pureResult
      let tailState : agreement.AgreementState :=
        { RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem secretState
          RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with kem := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ }
      change ((.ok (⟨.BeaconComplete completed, resultWord⟩ : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame), finalEnv), after) ∈
        support ((simulateQ modelService
          ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime)
            (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive 6 ⟨.Dh ⟨tailState, .First⟩, .atom⟩)).run thirdEnv)).run third) at tailSource
      have envSource := OracleComp.support_simulateQ_run'_subset modelService
        ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime)
          (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive 6 ⟨.Dh ⟨tailState, .First⟩, .atom⟩)).run thirdEnv) third
        (by rw [StateT.run'_eq, support_map]; exact ⟨_, tailSource, rfl⟩)
      have frameSource := OracleComp.support_simulateQ_run'_subset
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive 6 ⟨.Dh ⟨tailState, .First⟩, .atom⟩) thirdEnv
        (by rw [StateT.run'_eq, support_map]; exact ⟨_, envSource, rfl⟩)
      exact dh_tail_word tailState .First .atom 6 ⟨.BeaconComplete completed, resultWord⟩ frameSource
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.driver_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.driver_atom
