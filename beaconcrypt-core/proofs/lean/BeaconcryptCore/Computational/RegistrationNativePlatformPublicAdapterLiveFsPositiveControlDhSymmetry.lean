-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlResponseMetadata
/-! Exact typed control public-key evaluation and DH symmetry retain the original saved scalars. These are equations for the existing finite control data and introduce no production primitive assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource (dhWord)
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- The original native root-array conversion and typed peer view retain every source byte. -/
theorem control_peer_rootArray (root : RootOutput) :
    PqxdhPhase2GapDhSource.peer (PqxdhRootTableInitialization.rootArray root) = root := by
  apply Subtype.ext
  exact PqxdhRootTableInitialization.rootArray_bytes root

/-- The actual typed control setup evaluates its original masked public-key representation at the supplied scalar. -/
theorem control_setup_publicKey (hmac : PqxdhSecretInputKdf.HmacSha512) (scalar : PqxdhJointGapDh.ScalarBytes) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup hmac).dh.publicKey scalar =
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicWord scalar := by
  apply Subtype.ext
  change (RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicWord
    (PqxdhServerAuthWitnessDh.normalize scalar.toList)).toList = _
  rw [PqxdhServerAuthWitnessDh.normalize_word]
  rfl

/-- The actual initialized control Runtime has the same typed public-key evaluation; only that field is compared. -/
theorem control_runtime_publicKey {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (scalar : PqxdhJointGapDh.ScalarBytes) :
    (controlRuntime initial prepared).setup.dh.publicKey scalar =
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicWord scalar := by
  exact control_setup_publicKey controlHmac scalar

/-- The same saved control scalars produce equal native DH words under their original masked public representations. -/
theorem control_dhWord_public_comm (first second : RootOutput) :
    dhWord first (PqxdhRootTableInitialization.rootArray
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicWord second)) =
    dhWord second (PqxdhRootTableInitialization.rootArray
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicWord first)) := by
  simp only [dhWord, control_peer_rootArray]
  exact congrArg PqxdhRootTableInitialization.rootArray
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.agreement_public_comm first second)

/-- The actual initialized Runtime’s two typed public-key arrays obey that same exact control DH equation. -/
theorem control_runtime_dh_comm {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (first second : PqxdhJointGapDh.ScalarBytes) :
    let cfg := controlRuntime initial prepared
    dhWord first (PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey second)) =
      dhWord second (PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey first)) := by
  dsimp only
  rw [control_runtime_publicKey initial prepared second, control_runtime_publicKey initial prepared first]
  exact control_dhWord_public_comm first second

/-- Both actual control identity public coordinates evaluate to the original typed public key of that same saved seed. -/
theorem control_runtime_identity_public {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (seed : PqxdhJointIdentity.IdentitySeed) :
    let cfg := controlRuntime initial prepared
    (cfg.setup.joint.publicKeys seed).ed25519 = cfg.setup.dh.publicKey seed ∧
      (cfg.setup.joint.publicKeys seed).convertedX25519 = cfg.setup.dh.publicKey seed := by
  dsimp only
  rw [control_runtime_publicKey initial prepared seed]
  exact ⟨rfl, rfl⟩

/-- The four actual DH contributions agree in their original order, with the same final KEM bytes on both sides. -/
theorem control_runtime_ordered_dh_comm {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (serverSeed beaconSeed prekey oneTime ephemeral : PqxdhJointGapDh.ScalarBytes)
    (kem : List UInt8) :
    let cfg := controlRuntime initial prepared
    Pqxdh.pqxdhIKM
      (absBytes (dhWord serverSeed (PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey prekey))))
      (absBytes (dhWord ephemeral (PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey beaconSeed))))
      (absBytes (dhWord ephemeral (PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey prekey))))
      (absBytes (dhWord ephemeral (PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey oneTime)))) kem =
    Pqxdh.pqxdhIKM
      (absBytes (dhWord prekey (PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey serverSeed))))
      (absBytes (dhWord beaconSeed (PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey ephemeral))))
      (absBytes (dhWord prekey (PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey ephemeral))))
      (absBytes (dhWord oneTime (PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey ephemeral)))) kem := by
  dsimp only
  rw [control_runtime_dh_comm initial prepared serverSeed prekey,
    control_runtime_dh_comm initial prepared ephemeral beaconSeed,
    control_runtime_dh_comm initial prepared ephemeral prekey,
    control_runtime_dh_comm initial prepared ephemeral oneTime]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_peer_rootArray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_peer_rootArray
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_setup_publicKey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_setup_publicKey
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_runtime_publicKey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_runtime_publicKey
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_dhWord_public_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_dhWord_public_comm
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_runtime_dh_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_runtime_dh_comm
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_runtime_identity_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_runtime_identity_public
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_runtime_ordered_dh_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_runtime_ordered_dh_comm
