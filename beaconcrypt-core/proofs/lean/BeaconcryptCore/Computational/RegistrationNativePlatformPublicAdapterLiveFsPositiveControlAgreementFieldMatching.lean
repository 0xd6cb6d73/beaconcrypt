-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBundleScalarFields
/-! The same structured verified Init retains its actual public input fields, while the attached physical Ready retains the public identity of its original saved seed. These are forward byte-coordinate laws, not private-key inverses or whole-source success promises. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
section Fields
variable {I KemSK : Type} {base : OracleSpec I} {mlSource : RegistrationNativeMldsa.Source}

/-- Equality of the parsed structured tuple preserves its exact three native DH public fields; no scalar is reconstructed from these bytes. -/
theorem verified_owner_public_fields (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (verified : pqxdh.VerifiedInitKex)
    (matched : PqxdhHeadlineBridges.typedVerified verified =
      ((setup.joint.publicKeys owner.identitySeed).ed25519,
        ⟨PqxdhPhase2InputBytes.word owner.prekeyPublic,
          PqxdhPhase2InputBytes.word (PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)), owner.kemPublic⟩)) :
    verified.beacon_identity_public_key = PqxdhRootTableInitialization.rootArray (setup.joint.publicKeys owner.identitySeed).ed25519 ∧
    verified.beacon_prekey_public_key = owner.prekeyPublic ∧
    verified.beacon_one_time_public_key = PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime) := by
  have identity := congrArg (fun value => value.1) matched
  have prekey := congrArg (fun value => value.2.prekey) matched
  have oneTimeField := congrArg (fun value => value.2.oneTime) matched
  constructor
  · exact (PqxdhPhase2InputBytes.word_roundtrip verified.beacon_identity_public_key).symm.trans
      (congrArg PqxdhRootTableInitialization.rootArray identity)
  constructor
  · exact (PqxdhPhase2InputBytes.word_roundtrip verified.beacon_prekey_public_key).symm.trans
      ((congrArg PqxdhRootTableInitialization.rootArray prekey).trans (PqxdhPhase2InputBytes.word_roundtrip owner.prekeyPublic))
  · exact (PqxdhPhase2InputBytes.word_roundtrip verified.beacon_one_time_public_key).symm.trans
      ((congrArg PqxdhRootTableInitialization.rootArray oneTimeField).trans (PqxdhPhase2InputBytes.word_roundtrip _))

end Fields

section Physical
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
variable {n : Nat}
local notation "raw" => RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.generator view () 0 0#u64 ()

/-- The same attached packet's own returned Ready has its actual Server pin identity equal to the control public key of its original saved seed. -/
theorem control_ready_pin_identity :
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
    ∀ (packet : {value // value ∈ support raw})
      (ready : AdapterServerConstructorInitialized.Ready n Unit Unit source),
      packet.val.1.ready = some ready →
      ready.initial.state.server.pin.binding.identity_public_key =
        PqxdhRootTableInitialization.rootArray ((controlRuntime ready.initial controlPrepared).setup.dh.publicKey ready.initial.created.seed) := by
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
  let : PublicWrapperPlatform.CryptoOperations :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.cryptography controlTag controlHmac
  let : PublicWrapperPlatform.LocalOperations :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.localOperations controlHmac
  intro packet ready returned
  let cfg := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration controlTag controlHmac
  have supported := RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationNativeSupport.ready
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
    cfg.generator cfg.view cfg.views RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.objects
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.ensureInit
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverEd controlHmac)
    cfg.mlGeneration cfg.edGetter cfg.mlGetter () 0 0#u64 () packet ready returned
  have native := RegistrationNativeStartupIdentity.identity
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
    source RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.ensureInit 0 0#u64 ready.initial supported
  obtain ⟨_owned, _owners, _sessions, _consumed, _control, _ml, configured⟩ := control_ready_fields packet ready returned
  have pinned := congrArg (fun binding => binding.identity_public_key) configured.1
  exact pinned.trans (native.2.trans (congrArg PqxdhRootTableInitialization.rootArray
    (control_runtime_identity_public ready.initial controlPrepared ready.initial.created.seed).1))

/-- The same verified tuple and saved scalar fields give the exact original ordered Server/Beacon DH input equality, with the identical KEM tail retained. -/
theorem control_verified_ordered_root_input
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (verified : pqxdh.VerifiedInitKex) (serverSeed ephemeral : PqxdhJointGapDh.ScalarBytes) (kem : List UInt8)
    (matched : PqxdhHeadlineBridges.typedVerified verified =
      (((controlRuntime initial prepared).setup.joint.publicKeys owner.identitySeed).ed25519,
        ⟨PqxdhPhase2InputBytes.word owner.prekeyPublic,
          PqxdhPhase2InputBytes.word (PqxdhRootTableInitialization.rootArray ((controlRuntime initial prepared).setup.dh.publicKey oneTime)), owner.kemPublic⟩))
    (prekey : owner.prekeyPublic = PqxdhRootTableInitialization.rootArray ((controlRuntime initial prepared).setup.dh.publicKey owner.prekeyScalar)) :
    let cfg := controlRuntime initial prepared
    Pqxdh.pqxdhIKM
      (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord serverSeed verified.beacon_prekey_public_key))
      (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord ephemeral verified.beacon_identity_public_key))
      (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord ephemeral verified.beacon_prekey_public_key))
      (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord ephemeral verified.beacon_one_time_public_key)) kem =
    Pqxdh.pqxdhIKM
      (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord owner.prekeyScalar (PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey serverSeed))))
      (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord owner.identitySeed (PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey ephemeral))))
      (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord owner.prekeyScalar (PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey ephemeral))))
      (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord oneTime (PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey ephemeral)))) kem := by
  dsimp only
  obtain ⟨identity, prekeyField, oneTimeField⟩ := verified_owner_public_fields (controlRuntime initial prepared).setup owner oneTime verified matched
  rw [identity, prekeyField, oneTimeField, prekey,
    (control_runtime_identity_public initial prepared owner.identitySeed).1]
  exact control_runtime_ordered_dh_comm initial prepared serverSeed owner.identitySeed owner.prekeyScalar oneTime ephemeral kem

end Physical
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.verified_owner_public_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.verified_owner_public_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_ready_pin_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_ready_pin_identity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_verified_ordered_root_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_verified_ordered_root_input
