-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPhaseSteps
/-! Actual configured non-root agreement phases retain their complete reached H state. Their successful continuations follow internally from the original configured callback laws and actual supported results; no whole-prefix success, purity or source equation is supplied by a caller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- The complete actual ordinary Word step interpreted in the same cell World. -/
noncomputable def wordStepRun {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
    [AdapterSealPrimitive.Operations] (cfg : Runtime n source P KemSK E base) (exposed : Bool) (index : Nat)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (frame : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) (before : List (Option Handle) × StateH n source P KemSK) :=
  simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
    ((simulateQ (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge exposed index) (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step frame))).run before)

/-- Actual configured encapsulation advances with its genuine symbolic Word and preserves the sampled auxiliary and observations. -/
theorem control_encapsulate_step {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (server : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (input : state.input = .Server server status registration binding)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame × (List (Option Handle) × StateH n control Unit Unit)) :
    let cfg := controlRuntime initial prepared
    result ∈ support (wordStepRun cfg exposed index world stop ⟨.Encapsulate ⟨state⟩, word⟩ before) →
    ∃ ciphertext shared, result.1 = .ok ⟨.ConvertPublic ⟨{RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with
        kem_ciphertext := ciphertext, kem := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩}⟩, shared⟩ ∧
      result.2.2.1.1.server.world.auxiliary = before.2.1.1.server.world.auxiliary ∧
      result.2.1 = before.1 := by
  dsimp only
  intro supported
  let cfg := controlRuntime initial prepared
  have getter : (⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.EncapsulationPending).public_key =
      .ok (.Some registration.beacon_pq_public_key) := by
    have actual := (KeyAgreement.conversion_kem_requests_refine (RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero)).2.1
    simpa only [RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem, input] using actual
  dsimp only [wordStepRun] at supported
  rw [word_encapsulate_step state word _ getter] at supported
  obtain ⟨actual, member, same⟩ := mapped_old_support cfg exposed index world stop _ _ before result supported
  clear supported
  obtain ⟨ciphertext, shared, reply, auxiliary⟩ := control_server_encapsulate_some initial prepared exposed
    world stop registration.beacon_pq_public_key word before.2 actual member
  subst result
  refine ⟨ciphertext, shared, ?_, auxiliary, rfl⟩
  rw [reply]
  rfl

private theorem pair_of_map_pure {A S T : Type} (work : ProbComp (A × S)) (f : S → T)
    (a : A) (t : T) (mapped : Prod.map id f <$> work = pure (a, t))
    (actual : A × S) (supported : actual ∈ support work) :
    actual.1 = a ∧ f actual.2 = t := by
  have member : Prod.map id f actual ∈ support (Prod.map id f <$> work) := by
    rw [support_map]
    exact ⟨actual, supported, rfl⟩
  have same := OracleComp.eq_of_mem_support_pure _
    ((congrArg (fun w => Prod.map id f actual ∈ support w) mapped).mp member)
  exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩

/-- Actual configured public conversion retains its own complete state and the exact authenticated peer identity. -/
theorem control_public_step {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (server : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (input : state.input = .Server server status registration binding)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame × (List (Option Handle) × StateH n control Unit Unit)) :
    let cfg := controlRuntime initial prepared
    result ∈ support (wordStepRun cfg exposed index world stop ⟨.ConvertPublic ⟨state⟩, word⟩ before) →
    result.1 = .ok ⟨.ConvertSecret ⟨{RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with
        remote_identity := registration.beacon_identity_public_key}⟩, word⟩ ∧
      result.2.2.1.1.server.world.auxiliary = before.2.1.1.server.world.auxiliary ∧
      result.2.1 = before.1 := by
  dsimp only
  intro supported
  let cfg := controlRuntime initial prepared
  have getter : (⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.PublicConversionPending).public_key =
      .ok registration.beacon_identity_public_key := by
    have actual := (KeyAgreement.conversion_kem_requests_refine (RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero)).1
    simpa only [RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem, input] using actual
  dsimp only [wordStepRun] at supported
  rw [word_public_step state word _ getter] at supported
  obtain ⟨actual, member, same⟩ := mapped_old_support cfg exposed index world stop _ _ before result supported
  clear supported
  obtain ⟨reply, auxiliary⟩ := pair_of_map_pure _ _ _ _
    (control_old_convert_public initial prepared exposed world stop registration.beacon_identity_public_key word before.2)
    actual member
  subst result
  refine ⟨?_, auxiliary, rfl⟩
  rw [reply]
  rfl

/-- Actual configured identity conversion advances the same authenticated Server state to its first DH query. -/
theorem control_secret_step {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (server : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (input : state.input = .Server server status registration binding)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame × (List (Option Handle) × StateH n control Unit Unit)) :
    let cfg := controlRuntime initial prepared
    result ∈ support (wordStepRun cfg exposed index world stop ⟨.ConvertSecret ⟨state⟩, word⟩ before) →
    result.1 = .ok ⟨.Dh ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, .First⟩, word⟩ ∧
      result.2.2.1.1.server.world.auxiliary = before.2.1.1.server.world.auxiliary ∧
      result.2.1 = before.1 := by
  dsimp only
  intro supported
  let cfg := controlRuntime initial prepared
  dsimp only [wordStepRun] at supported
  rw [word_secret_step] at supported
  obtain ⟨actual, member, same⟩ := mapped_old_support cfg exposed index world stop _ _ before result supported
  clear supported
  obtain ⟨reply, auxiliary⟩ := pair_of_map_pure _ _ _ _
    (control_old_convert_secret initial prepared exposed world stop word before.2) actual member
  subst result
  refine ⟨?_, auxiliary, rfl⟩
  rw [reply]
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance, agreement.SecretConversionPending.resume, ite_true, RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem, input]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.wordStepRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.wordStepRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_encapsulate_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_encapsulate_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_public_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_public_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_secret_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_secret_step
