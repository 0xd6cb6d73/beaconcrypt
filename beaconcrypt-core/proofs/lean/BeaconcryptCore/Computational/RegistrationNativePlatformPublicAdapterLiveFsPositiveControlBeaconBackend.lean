-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlFinishPreparation
/-! Beacon agreement uses its actual saved identity seed, prekey and one-time scalar. Its classical callback equations retain the complete H state and original source operands, separately from the routed KEM and root callbacks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}

/-- A literal pure classical callback performs no World or cell query and retains the same complete H state. -/
theorem beacon_classical_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (query : RegistrationNativeKemInterface.OtherRequest)
    (reply : RegistrationNativeKemInterface.OtherSpec.Range query) (before : StateH n source P KemSK)
    (localReply : Prod.fst <$> (RegistrationNativeKemBackend.beaconOther setup owner.prekeyScalar query).run
      ⟨owner.identitySeed, some oneTime, some owner.kemHandle⟩ = pure reply) :
    (beaconKernelH setup selected pairs publicKey challenge exposed owner oneTime (.inl (.inl query))).run before =
      pure (reply, before) := by
  have equality := congrArg
    (fun work : ProbComp (RegistrationNativeKemInterface.OtherSpec.Range query) =>
      (simulateQ (beaconCoinsH (n := n) (source := source) (P := P) (KemSK := KemSK)) work).run before) localReply
  exact equality.trans (by rw [simulateQ_pure, StateT.run_pure])

private theorem beacon_old_pure
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range query)
    (core : simulateQ (beaconKernelH (n := n) (source := source) (P := P)
      setup selected pairs publicKey challenge exposed owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query) = pure reply)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK) :
    ((((beaconOldH setup selected pairs publicKey challenge exposed owner oneTime query).run owners).run environment).run before) =
      pure (((reply, owners), {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1}), before) := by
  rw [beaconOldH, core]
  rfl

section Control
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource (dhWord)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- Actual Beacon public conversion keeps the supplied fixed-width key and complete H state. -/
theorem control_beacon_convert_public
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner control)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (key : Array U8 32#usize)
    (before : StateH n control Unit Unit) :
    let cfg := controlRuntime initial prepared
    (beaconKernelH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime
      (.inl (.inl (.convertPublic key)))).run before = pure (.Some key, before) := by
  dsimp only
  let cfg := controlRuntime initial prepared
  apply beacon_classical_run cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime
    (.convertPublic key) (.Some key) before
  change (pure (RegistrationPublicConversion.convert
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto controlHmac) key) : ProbComp _) = _
  unfold RegistrationPublicConversion.convert
  change (pure (match PqxdhServerAuthExperiment.toWord32 (PqxdhRefinement.absBytes key) with
    | none => core.option.Option.None
    | some value => .Some value) : ProbComp _) = _
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.parsed]
  rfl

/-- Original secret conversion uses the saved actual Beacon identity and retains the complete H state. -/
theorem control_beacon_identity_run
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner control)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (before : StateH n control Unit Unit) :
    let cfg := controlRuntime initial prepared
    (beaconKernelH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime
      (.inl (.inl (.convertSecret .LocalIdentity)))).run before = pure (true, before) := by
  dsimp only
  let cfg := controlRuntime initial prepared
  apply beacon_classical_run cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime
    (.convertSecret .LocalIdentity) true before
  change (pure (RegistrationServerRoleBackend.selectedConversion cfg.setup.source.crypto
    (cfg.setup.secretOfSeed owner.identitySeed)) : ProbComp Bool) = _
  rw [RegistrationServerRoleBackend.selected_conversion cfg.setup cfg.representation owner.identitySeed]
  rfl

private theorem beacon_static_reply (seed : PqxdhJointIdentity.IdentitySeed) (key : Array U8 32#usize) :
    RegistrationAgreementRoot.nativeOption
      (((RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup controlHmac).joint.staticDh
        seed (PqxdhPhase2GapDhSource.peer key)).map PqxdhRootTableInitialization.rootArray) =
      .Some (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord seed key) := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.joint PqxdhJointIdentity.sourceDhReply
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.secret_converted, List.Vector.toList_mk,
    PqxdhServerAuthWitnessDh.raw_nonzero, ↓reduceIte]
  simp only [PqxdhServerAuthWitnessDh.rawAgreement, PqxdhServerAuthWitnessDh.normalize_word]
  rfl

private theorem beacon_scalar_reply (scalar : PqxdhJointGapDh.ScalarBytes) (key : Array U8 32#usize) :
    RegistrationAgreementRoot.nativeOption
      ((PqxdhJointGapDh.sourceScalarDh (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto controlHmac)
        scalar (PqxdhPhase2GapDhSource.peer key)).map PqxdhRootTableInitialization.rootArray) =
      .Some (dhWord scalar key) := by
  have nonzero : (PqxdhServerAuthWitnessDh.agreement scalar (PqxdhPhase2GapDhSource.peer key)).toList ≠ Pqxdh.zero32 := by
    simpa only [PqxdhServerAuthWitnessDh.rawAgreement, PqxdhServerAuthWitnessDh.normalize_word] using
      PqxdhServerAuthWitnessDh.raw_nonzero scalar.toList (PqxdhPhase2GapDhSource.peer key).toList
  unfold PqxdhJointGapDh.sourceScalarDh
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto,
    List.Vector.toList_mk, PqxdhServerAuthWitnessDh.rawAgreement, PqxdhServerAuthWitnessDh.normalize_word]
  rw [ite_eq_right nonzero]
  rfl

/-- The role-specific reply retains the actual saved identity, prekey and one-time DH values, including the unsupported Server-only role. -/
noncomputable def beaconDhReply (owner : RegistrationNativeBeaconFrontend.Owner control)
    (oneTime : PqxdhJointGapDh.ScalarBytes) : agreement.DhSecretRole → Array U8 32#usize → core.option.Option (Array U8 32#usize)
  | .LocalIdentity, key => .Some (dhWord owner.identitySeed key)
  | .BeaconPrekey, key => .Some (dhWord owner.prekeyScalar key)
  | .BeaconOneTime, key => .Some (dhWord oneTime key)
  | .ServerEphemeral, _ => .None

/-- Each actual Beacon DH callback retains its original saved role operand and the complete H state. -/
theorem control_beacon_dh_run
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner control)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (role : agreement.DhSecretRole) (key : Array U8 32#usize)
    (before : StateH n control Unit Unit) :
    let cfg := controlRuntime initial prepared
    (beaconKernelH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime
      (.inl (.inl (.dh ⟨role, key⟩)))).run before = pure (beaconDhReply owner oneTime role key, before) := by
  dsimp only
  let cfg := controlRuntime initial prepared
  apply beacon_classical_run cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime
    (.dh ⟨role, key⟩) (beaconDhReply owner oneTime role key) before
  cases role with
  | LocalIdentity =>
    exact congrArg (fun reply => (pure reply : ProbComp (core.option.Option (Array U8 32#usize))))
      (beacon_static_reply owner.identitySeed key)
  | BeaconPrekey =>
    exact congrArg (fun reply => (pure reply : ProbComp (core.option.Option (Array U8 32#usize))))
      (beacon_scalar_reply owner.prekeyScalar key)
  | BeaconOneTime =>
    exact congrArg (fun reply => (pure reply : ProbComp (core.option.Option (Array U8 32#usize))))
      (beacon_scalar_reply oneTime key)
  | ServerEphemeral => rfl

/-- Actual Beacon public conversion retains the original local request journal and every owner/observed H state. -/
theorem control_beacon_old_convert_public
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner control)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (word : RegistrationNativeSecretWord.Word)
    (key : Array U8 32#usize) (owners : RegistrationNativeBeaconFrontend.State control) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n control Unit Unit) :
    let cfg := controlRuntime initial prepared
    ((((beaconOldH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime
      (.convertPublic key, word)).run owners).run environment).run before) =
      pure (((.Some key, owners), {environment with requests := (environment.requests ++
        RegistrationWorldAgreement.recorded (.convertPublic key))}), before) := by
  dsimp only
  let cfg := controlRuntime initial prepared
  have core : simulateQ (beaconKernelH (n := n) (source := control) (P := Unit)
      cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle)
        (.convertPublic key, word)) = pure (.Some key) := by
    exact (simulateQ_spec_query
      (beaconKernelH (n := n) (source := control) (P := Unit)
        cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime)
      (.inl (.inl (.convertPublic key)))).trans (funext fun actual =>
        control_beacon_convert_public initial prepared exposed owner oneTime key actual)
  exact beacon_old_pure cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime
    (.convertPublic key, word) (.Some key) core owners environment before

/-- Actual saved-identity conversion retains the original local journal and all owner/observed H fields. -/
theorem control_beacon_old_identity
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner control)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (word : RegistrationNativeSecretWord.Word)
    (owners : RegistrationNativeBeaconFrontend.State control) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n control Unit Unit) :
    let cfg := controlRuntime initial prepared
    ((((beaconOldH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime
      (.convertSecret .LocalIdentity, word)).run owners).run environment).run before) =
      pure (((true, owners), {environment with requests := (environment.requests ++
        RegistrationWorldAgreement.recorded (.convertSecret .LocalIdentity))}), before) := by
  dsimp only
  let cfg := controlRuntime initial prepared
  have core : simulateQ (beaconKernelH (n := n) (source := control) (P := Unit)
      cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle)
        (.convertSecret .LocalIdentity, word)) = pure true := by
    exact (simulateQ_spec_query
      (beaconKernelH (n := n) (source := control) (P := Unit)
        cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime)
      (.inl (.inl (.convertSecret .LocalIdentity)))).trans (funext fun actual =>
        control_beacon_identity_run initial prepared exposed owner oneTime actual)
  exact beacon_old_pure cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime
    (.convertSecret .LocalIdentity, word) true core owners environment before

/-- Actual saved-role DH retains its precise original local journal and all complete observed H effects. -/
theorem control_beacon_old_dh
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner control)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (word : RegistrationNativeSecretWord.Word)
    (role : agreement.DhSecretRole) (key : Array U8 32#usize) (owners : RegistrationNativeBeaconFrontend.State control) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n control Unit Unit) :
    let cfg := controlRuntime initial prepared
    ((((beaconOldH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime
      (.dh ⟨role, key⟩, word)).run owners).run environment).run before) =
      pure (((beaconDhReply owner oneTime role key, owners), {environment with requests := (environment.requests ++
        RegistrationWorldAgreement.recorded (.dh ⟨role, key⟩))}), before) := by
  dsimp only
  let cfg := controlRuntime initial prepared
  have core : simulateQ (beaconKernelH (n := n) (source := control) (P := Unit)
      cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle)
        (.dh ⟨role, key⟩, word)) = pure (beaconDhReply owner oneTime role key) := by
    exact (simulateQ_spec_query
      (beaconKernelH (n := n) (source := control) (P := Unit)
        cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime)
      (.inl (.inl (.dh ⟨role, key⟩)))).trans (funext fun actual =>
        control_beacon_dh_run initial prepared exposed owner oneTime role key actual)
  exact beacon_old_pure cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime
    (.dh ⟨role, key⟩, word) (beaconDhReply owner oneTime role key) core owners environment before

end Control

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_classical_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_classical_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_convert_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_convert_public

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_identity_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_identity_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beaconDhReply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beaconDhReply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_dh_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_dh_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_old_convert_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_old_convert_public

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_old_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_old_identity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_old_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_old_dh
