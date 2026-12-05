-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishDriver
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishCompletion
import BeaconcryptCore.Computational.RegistrationResponseNormal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishRoot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishGetter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishTail
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishKeys
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomLink
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement
/-! The actual Beacon agreement entry retains every binding rejection and supplies the same successful driver read. -/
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

open PqxdhRefinement
local notation "Env" => RegistrationWorldAgreementCompiler.EnvState Auxiliary
private theorem begin_shape (authenticated : registration.AuthenticatedResponse) :
    (∃ reason, agreement.begin_beacon_agreement authenticated = .ok (.Rejected reason)) ∨
    ∃ state : agreement.AgreementState, agreement.begin_beacon_agreement authenticated = .ok (.ConvertPublic ⟨{state with input := .Beacon authenticated.control authenticated.binding authenticated.packet.public authenticated.packet.application}⟩) := by
  by_cases identifier : authenticated.control.expected_server_binding.identity_key_id = authenticated.binding.server_pin.binding.identity_key_id
  · by_cases key : absBytes authenticated.control.expected_server_binding.identity_public_key = absBytes authenticated.binding.server_pin.binding.identity_public_key
    · have coherent : authenticated.control.expected_server_binding = authenticated.binding.server_pin.binding := by
        have arrays : authenticated.control.expected_server_binding.identity_public_key = authenticated.binding.server_pin.binding.identity_public_key :=
          Subtype.ext ((absBytes_inj_iff _ _).mp key)
        cases left : authenticated.control.expected_server_binding
        cases right : authenticated.binding.server_pin.binding
        simp only [left, right] at identifier arrays ⊢
        cases arrays
        cases identifier
        rfl
      rw [KeyAgreement.beacon_entry_refines authenticated coherent]
      let initial : agreement.AgreementState :=
        { input := .Beacon authenticated.control authenticated.binding authenticated.packet.public authenticated.packet.application
          remote_identity := RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
          ephemeral_public_key := RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
          kem_ciphertext := Array.repeat 1088#usize 0#u8
          dh1 := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
          dh2 := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
          dh3 := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
          dh4 := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
          kem := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ }
      exact Or.inr ⟨initial, rfl⟩
    · apply Or.inl
      refine ⟨.Some ⟨authenticated.control.expected_server_binding.identity_key_id⟩, ?_⟩
      simp [agreement.begin_beacon_agreement, registration.AuthenticatedResponse.into_parts,
        pqxdh.BeaconInitSent.impl.expected_server_binding, session.CompletedRegistrationBinding.impl.server_pin,
        session.ServerAuthenticationPin.impl.binding, core.Array.Insts.CoreCmpPartialEqArray.ne,
        array_eq_abs, pqxdh.beacon_abort_init, identifier, key]
  · have different : authenticated.control.expected_server_binding.identity_key_id.val ≠ authenticated.binding.server_pin.binding.identity_key_id.val :=
      fun same => identifier (UScalar.eq_of_val_eq same)
    apply Or.inl
    refine ⟨.Some ⟨authenticated.control.expected_server_binding.identity_key_id⟩, ?_⟩
    simp [agreement.begin_beacon_agreement, registration.AuthenticatedResponse.into_parts,
      pqxdh.BeaconInitSent.impl.expected_server_binding, session.CompletedRegistrationBinding.impl.server_pin,
      session.ServerAuthenticationPin.impl.binding, pqxdh.beacon_abort_init, different]

private theorem rejected_driver (fuel : Nat) (reason : core.option.Option pqxdh.BeaconAborted) (word : Word) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel ⟨.Rejected reason, word⟩ = pure (.ok ⟨.Rejected reason, word⟩) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    simpa only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, pure_bind,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith] using ih

theorem entry_read (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) (handle : owner.kemHandle = selected)
    (target : PqxdhPhase2InputBytes.ciphertext authenticated.packet.public.kem_cipher_text = challenge)
    (completed : agreement.BeaconAgreement) (resultWord : Word) (environment finalEnv : Env) (before after : ModelState)
    (pair : MlKem768PublicKey × KemSK) (present : before.1.2.1.1.keys[selected]? = some pair)
    (called : ((.ok (⟨.BeaconComplete completed, resultWord⟩ : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame), finalEnv), after) ∈
      support ((simulateQ modelService ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)).run environment)).run before)) :
    ∃ read ∈ after.1.2.2.drop before.1.2.2.length, read.word = .atom ∧ read.reply = .Some completed.root.bytes := by
  rcases begin_shape authenticated with rejected | started
  · obtain ⟨reason, rejected⟩ := rejected
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon, rejected,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith] at called
    change ((.ok (⟨.BeaconComplete completed, resultWord⟩ : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame), finalEnv), after) ∈
      support ((simulateQ modelService ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive 9 ⟨.Rejected reason, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩)).run environment)).run before) at called
    simp [rejected_driver, simulateQ_pure, StateT.run_pure] at called
  · obtain ⟨state, started⟩ := started
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon, started,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith] at called
    have atom := driver_atom setup ambient selected pairs publicKey challenge candidate root exposed owner oneTime state
      authenticated.control authenticated.binding authenticated.packet.public authenticated.packet.application
      RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial resultWord handle target completed environment finalEnv before after pair present called
    obtain ⟨read, presentRead, word, reply⟩ := driver_read setup ambient selected pairs publicKey challenge candidate root exposed owner oneTime
      ⟨{state with input := .Beacon authenticated.control authenticated.binding authenticated.packet.public authenticated.packet.application}⟩
      RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial 9 ⟨.BeaconComplete completed, resultWord⟩ completed environment finalEnv before after rfl called
    exact ⟨read, presentRead, word.trans atom, reply⟩
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.entry_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.entry_read
