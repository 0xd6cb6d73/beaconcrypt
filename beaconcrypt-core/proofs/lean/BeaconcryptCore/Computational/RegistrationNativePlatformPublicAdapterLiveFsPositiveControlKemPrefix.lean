-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlControlBackend
/-! Actual private KEM callbacks retain the entire reached Native carrier and expose their original symbolic ciphertext/Word reply. No atom is equated with native shared bytes, and provider phase, pool, masks and journal effects remain part of the complete H state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Every actual provider outcome retains the complete Native carrier while keeping its genuine reached provider state. -/
theorem provider_native {Value : Type}
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((providerWorkH work).run before)) :
    result.2.1.1 = before.1.1 := by
  simp only [providerWorkH, StateT.run, support_map] at supported
  obtain ⟨actual, _member, rfl⟩ := supported
  rfl

/-- Every actual routed private KEM branch preserves the full Native state, including its actual ephemeral auxiliary value. -/
theorem kem_native {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((kemProviderH setup selected pairs publicKey challenge exposed query).run before)) :
    result.2.1.1 = before.1.1 := by
  unfold kemProviderH at supported
  split at supported
  · split at supported <;> exact provider_native _ before result supported
  · exact provider_native _ before result supported

variable {I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (seed : PqxdhJointIdentity.IdentitySeed) (selected : Nat)
variable (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable (exposed : Bool)

private theorem encapsulated_body (key : Array U8 1184#usize) (word : RegistrationNativeSecretWord.Word)
    (valid : checks.kemKey (RegistrationRootInput.pqKey key) = true) :
    simulateQ (serverKernelH (n := n) (source := source) (P := P)
      setup checks representation seed selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks (.encapsulate (.Some key), word)) =
      (fun result : PqxdhKemIndCca.MlKem768Ciphertext × RegistrationNativeSecretWord.Word =>
        core.option.Option.Some (PqxdhAcceptedRegistration.ciphertextArray result.1, result.2)) <$>
          kemProviderH setup selected pairs publicKey challenge exposed (.inr (.inr (RegistrationRootInput.pqKey key))) := by
  have called : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server (KemSK := KemSK) checks
      (.encapsulate (.Some key), word) : OracleComp
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK)
          (core.option.Option (Array U8 1088#usize × RegistrationNativeSecretWord.Word))) =
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate (RegistrationRootInput.pqKey key) := by
    change (if checks.kemKey (RegistrationRootInput.pqKey key) = true then _ else _) = _
    exact ite_eq_left valid
  rw [called]
  refine (simulateQ_map
    (serverKernelH (n := n) (source := source) (P := P) setup checks representation seed selected pairs publicKey challenge exposed)
    ((RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).query
      (Sum.inl (Sum.inr (Sum.inr (RegistrationRootInput.pqKey key)))))
    (fun result : PqxdhKemIndCca.MlKem768Ciphertext × RegistrationNativeSecretWord.Word =>
      core.option.Option.Some (PqxdhAcceptedRegistration.ciphertextArray result.1, result.2))).trans ?_
  exact congrArg (fun work : HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (PqxdhKemIndCca.MlKem768Ciphertext × RegistrationNativeSecretWord.Word) =>
        (fun result => core.option.Option.Some (PqxdhAcceptedRegistration.ciphertextArray result.1, result.2)) <$> work)
    (simulateQ_spec_query
      (serverKernelH setup checks representation seed selected pairs publicKey challenge exposed)
      (Sum.inl (Sum.inr (Sum.inr (RegistrationRootInput.pqKey key)))))

private theorem peel_state_map {A B : Type} (f : A → B)
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (before : StateH n source P KemSK) (result : B × StateH n source P KemSK)
    (supported : result ∈ support ((f <$> work).run before)) :
    ∃ actual ∈ support (work.run before), result = (f actual.1, actual.2) := by
  rw [StateT.run_map, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact ⟨actual, member, rfl⟩

/-- Actual admitted Server encapsulation returns its own ciphertext and symbolic Word while retaining the reached classical auxiliary state. -/
theorem server_encapsulate_some (key : Array U8 1184#usize) (word : RegistrationNativeSecretWord.Word)
    (before : StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range
      (.encapsulate (.Some key), word) × StateH n source P KemSK)
    (valid : checks.kemKey (RegistrationRootInput.pqKey key) = true)
    (supported : result ∈ support ((serverOldH setup checks representation seed selected pairs publicKey challenge exposed
      (.encapsulate (.Some key), word)).run before)) :
    ∃ ciphertext shared, result.1 = .Some (ciphertext, shared) ∧
      result.2.1.1.server.world.auxiliary = before.1.1.server.world.auxiliary := by
  rw [serverOldH, StateT.run_bind, server_journal_run, pure_bind] at supported
  rw [encapsulated_body setup checks representation seed selected pairs publicKey challenge exposed key word valid] at supported
  obtain ⟨actual, member, rfl⟩ := peel_state_map _ _ _ result supported
  have native := kem_native setup selected pairs publicKey challenge exposed
    (.inr (.inr (RegistrationRootInput.pqKey key))) _ actual member
  have auxiliary := congrArg (fun value : NativeH n source P => value.server.world.auxiliary) native
  exact ⟨_, _, rfl, auxiliary⟩

local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- Configured actual Server encapsulation discharges its key check internally and retains its full symbolic reply and auxiliary state in every cell World. -/
theorem control_server_encapsulate_some
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (key : Array U8 1184#usize) (word : RegistrationNativeSecretWord.Word)
    (before : StateH n control Unit Unit)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range
      (.encapsulate (.Some key), word) × StateH n control Unit Unit) :
    let cfg := controlRuntime initial prepared
    result ∈ support (simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
        RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
      ((serverOldH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge exposed (.encapsulate (.Some key), word)).run before)) →
    ∃ ciphertext shared, result.1 = .Some (ciphertext, shared) ∧
      result.2.1.1.server.world.auxiliary = before.1.1.server.world.auxiliary := by
  dsimp only
  intro supported
  let cfg := controlRuntime initial prepared
  exact server_encapsulate_some cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected
    cfg.pairs cfg.publicKey cfg.challenge exposed key word before result rfl
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.provider_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.provider_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.kem_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.kem_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_encapsulate_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_encapsulate_some

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_server_encapsulate_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_server_encapsulate_some
