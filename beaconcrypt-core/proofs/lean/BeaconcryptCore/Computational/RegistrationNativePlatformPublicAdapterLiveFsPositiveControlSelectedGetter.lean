-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCredentialKey
/-! The original exposed matching getter retains its discarded shared-secret draw, exact ciphertext and symbolic atom. Its real private-pool marker and complete reached Word state are preserved at the actual callback boundary. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {I KemSK : Type} {base : OracleSpec I}

/-- The literal first matching Early getter retains its original discarded draw before returning the challenge and atom. -/
theorem early_matching_run (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (before : RegistrationNativeSecretWordKemProvider.State KemSK) (fresh : before.2 = none) :
    (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
      (.inr (.inr publicKey))).run before = (do
        let _ ← uniformSample PqxdhKemIndCca.MlKemSharedSecret
        pure ((challenge, RegistrationNativeSecretWord.Word.atom), (before.1, some challenge)) : ProbComp _) := by
  simp only [RegistrationNativeSecretWordKemEarly.early, StateT.run, fresh, ite_true, pure_bind]

/-- Actual H getter mapping retains the original draw and every complete native/provider/receipt/cache field. -/
theorem matching_getter_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (before : StateH n source P KemSK) (fresh : before.1.2.1.2 = none) :
    (kemProviderH setup selected pairs publicKey challenge true (.inr (.inr publicKey))).run before = (do
      let _ ← simulateQ coins (uniformSample PqxdhKemIndCca.MlKemSharedSecret)
      pure ((challenge, RegistrationNativeSecretWord.Word.atom),
        ((before.1.1, ((before.1.2.1.1, some challenge), before.1.2.2)), before.2))) := by
  change (fun result => (result.1, ((before.1.1, (result.2, before.1.2.2)), before.2))) <$>
    simulateQ coins ((RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
      (.inr (.inr publicKey))).run before.1.2.1) = _
  rw [early_matching_run setup selected pairs publicKey challenge before.1.2.1 fresh]
  simp only [simulateQ_bind, simulateQ_pure, map_bind, map_pure]

/-- Every supported matching getter result has its exact challenge, atom and complete actual reached state under any cell interpreter. -/
theorem matching_getter_supported {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (cells : QueryImpl CellSpec ProbComp)
    (before : StateH n source P KemSK)
    (result : (PqxdhKemIndCca.MlKem768Ciphertext × RegistrationNativeSecretWord.Word) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((kemProviderH setup selected pairs publicKey challenge true (.inr (.inr publicKey))).run before)))
    (fresh : before.1.2.1.2 = none) :
    result = ((challenge, RegistrationNativeSecretWord.Word.atom),
      ((before.1.1, ((before.1.2.1.1, some challenge), before.1.2.2)), before.2)) := by
  have original := PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported
  rw [matching_getter_run setup selected pairs publicKey challenge before fresh, mem_support_bind_iff] at original
  obtain ⟨_, _drawn, returned⟩ := original
  exact OracleComp.eq_of_mem_support_pure _ returned

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (seed : PqxdhJointIdentity.IdentitySeed) (selected : Nat)
variable (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable (exposed : Bool)

private theorem selected_encapsulation_body (key : Array U8 1184#usize) (word : RegistrationNativeSecretWord.Word)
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

set_option backward.isDefEq.respectTransparency false in
/-- The actual journaled matching encapsulation returns its original challenge and atom, preserving the actual pool and reached auxiliary state. -/
theorem server_matching_getter_supported
    (cells : QueryImpl CellSpec ProbComp)
    (key : Array U8 1184#usize) (word : RegistrationNativeSecretWord.Word)
    (before : StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range
      (.encapsulate (.Some key), word) × StateH n source P KemSK)
    (valid : checks.kemKey (RegistrationRootInput.pqKey key) = true)
    (matching : RegistrationRootInput.pqKey key = publicKey)
    (fresh : before.1.2.1.2 = none)
    (supported : result ∈ support (simulateQ cells
      ((serverOldH setup checks representation seed selected pairs publicKey challenge true
        (.encapsulate (.Some key), word)).run before))) :
    result.1 = .Some (PqxdhAcceptedRegistration.ciphertextArray challenge, RegistrationNativeSecretWord.Word.atom) ∧
      result.2.1.2.1 = (before.1.2.1.1, some challenge) ∧
      result.2.1.1.server.world.auxiliary = before.1.1.server.world.auxiliary := by
  rw [serverOldH, StateT.run_bind, server_journal_run, pure_bind,
    selected_encapsulation_body setup checks representation seed selected pairs publicKey challenge true key word valid] at supported
  rw [StateT.run_map, simulateQ_map, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  rw [matching] at member
  have same := matching_getter_supported setup selected pairs publicKey challenge cells _ actual member fresh
  subst actual
  exact ⟨rfl, rfl, rfl⟩

/-- Actual journaled scalar generation preserves the whole private provider while retaining all original auxiliary and journal effects. -/
theorem server_generate_provider_view
    (cells : QueryImpl CellSpec ProbComp) (role : agreement.EphemeralRole)
    (word : RegistrationNativeSecretWord.Word) (before : StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range
      (.generate role, word) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((serverOldH setup checks representation seed selected pairs publicKey challenge exposed
        (.generate role, word)).run before))) :
    providerView result.2 = providerView before := by
  have original := PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported
  rw [serverOldH, StateT.run_bind, server_journal_run, pure_bind] at original
  have body : simulateQ (serverKernelH (n := n) (source := source) (P := P)
      setup checks representation seed selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks (.generate role, word)) =
      primitiveOtherH setup checks representation seed (.generate role) :=
    simulateQ_spec_query (serverKernelH (n := n) (source := source) (P := P)
      setup checks representation seed selected pairs publicKey challenge exposed)
      (Sum.inl (Sum.inl (.generate role)))
  rw [body] at original
  have frame := primitive_provider_view setup checks representation seed (.generate role) _ result original
  exact frame

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.early_matching_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.early_matching_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.matching_getter_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.matching_getter_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.matching_getter_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.matching_getter_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_matching_getter_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_matching_getter_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_generate_provider_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_generate_provider_view
