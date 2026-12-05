-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPlatformProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformBundleEncodingMap
/-! The actual concrete H writer and complete mixed Bundle program normalize to the original free Beacon Bundle after its public byte conversion. Original trusted callbacks remain supplied as data, all refusal/Rust branches remain in the syntax, and both local states plus the complete H state stay threaded continuously. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- The original full Bundle program with its actual concrete successful writer retains the original free Bundle and all local poststates. -/
theorem bundle_body_program {n : Nat} {I KemSK : Type} {base : OracleSpec I}
    {source : RegistrationNativeMldsa.Source}
    (trusted : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK)
      (HM (n := n) (source := source) (P := Unit) (KemSK := KemSK)))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) :
    RegistrationNativePlatformBundleEncodingMap.optional (fun bytes : alloc.vec.Vec U8 => TranscriptAuthParts.absSlice bytes) <$>
      RegistrationNativePlatformGenericBundle.evaluate (Auxiliary := RegistrationServerRoleBackend.State)
        (trusted + (fun query => platformWorkH (n := n) (source := source) (KemSK := KemSK) (RegistrationNativePlatformConcreteSource.writer (Platform := Unit) (E := Unit)
          (fun _ => pure (.Ok ())) query)))
        (RegistrationNativePlatformGenericBundle.program (n := n) Unit setup source index) =
      RegistrationNativePlatformGenericBundle.liftLegacy trusted
        (RegistrationNativeBeaconFrontend.bundle setup source RegistrationNativeConcreteCodec.wire index) := by
  rw [RegistrationNativePlatformGenericBundle.program_evaluate]
  change RegistrationNativePlatformBundleEncodingMap.optional (fun bytes : alloc.vec.Vec U8 => TranscriptAuthParts.absSlice bytes) <$>
    RegistrationNativePlatformGenericBundle.bundle trusted setup source
      (RegistrationNativePlatformGenericBundle.encoderWith
        (fun query => platformWorkH (RegistrationNativePlatformConcreteSource.writer (Platform := Unit) (E := Unit)
          (fun _ => pure (.Ok ())) query))) index = _
  have encoders : RegistrationNativePlatformGenericBundle.encoderWith (E := Unit)
      (m := HM (n := n) (source := source) (P := Unit) (KemSK := KemSK))
      (source := source) (Auxiliary := RegistrationServerRoleBackend.State)
      (fun query => platformWorkH (RegistrationNativePlatformConcreteSource.writer
        (Platform := Unit) (E := Unit) (fun _ => pure (.Ok ())) query)) =
      (fun view => pure (.ok (.Some (RegistrationNativeSourceWriterReadback.initVector view)))) :=
    funext (platform_encoder (n := n) (source := source) (KemSK := KemSK))
  rw [encoders, RegistrationNativePlatformBundleEncodingMap.bundle_map]
  simp only [map_pure]
  change RegistrationNativePlatformGenericBundle.bundle trusted setup source
    (fun view => pure (.ok (.Some (TranscriptAuthParts.absSlice
      (RegistrationNativeSourceWriterReadback.initVector view))))) index = _
  have literal : ((fun view : registration.InitView => pure (.ok (.Some (TranscriptAuthParts.absSlice
      (RegistrationNativeSourceWriterReadback.initVector view))))) :
      registration.InitView → RegistrationNativePlatformGenericBundle.M source RegistrationServerRoleBackend.State
        (HM (n := n) (source := source) (P := Unit) (KemSK := KemSK)) (RustM (core.option.Option Pqxdh.Bytes))) =
      (fun view => RegistrationNativePlatformGenericBundle.liftLegacy trusted
        (pure (.ok (RegistrationNativeConcreteCodec.wire.encodeInit view)))) :=
    funext (fun view => by rw [RegistrationNativePlatformGenericBundle.liftLegacy_pure,
      RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter.encoded])
  rw [literal, ← RegistrationNativePlatformBundleEncodingMap.bundle_lift,
    RegistrationNativePlatformBundle.bundle_pure]


open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
open PqxdhSecretInputKdf (RootOutput HmacSha512)

/-- The additive tagged source tree retains its actual tagged H callbacks while exposing the original free publication body. -/
theorem bundle_tagged_body {n : Nat} (tag : RootOutput) (hmac : HmacSha512)
    (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup tag hmac))
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × Unit))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (index : Nat) :
    let setup := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup tag hmac
    let trusted := trustedCreateH (n := n) (source := source) (P := Unit)
      setup checks representation created selected pairs publicKey challenge
    RegistrationNativePlatformBundleEncodingMap.optional (fun bytes : alloc.vec.Vec U8 => TranscriptAuthParts.absSlice bytes) <$>
      RegistrationNativePlatformGenericBundle.evaluate (Auxiliary := RegistrationServerRoleBackend.State)
        (bundleHandlerH (n := n) (source := source) (P := Unit) setup checks representation created selected pairs publicKey challenge
          (RegistrationNativePlatformConcreteSource.writer (Platform := Unit) (E := Unit) (fun _ => pure (.Ok ()))))
        (RegistrationNativePlatformGenericBundle.program Unit setup source index) =
      RegistrationNativePlatformGenericBundle.liftLegacy trusted
        (RegistrationNativeBeaconFrontend.bundle
          (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac)
          source RegistrationNativeConcreteCodec.wire index) := by
  dsimp only
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAdministrative.bundle_program]
  have handlers : bundleHandlerH (n := n) (source := source) (P := Unit)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup tag hmac)
      checks representation created selected pairs publicKey challenge
      (RegistrationNativePlatformConcreteSource.writer (Platform := Unit) (E := Unit) (fun _ => pure (.Ok ()))) =
      ((trustedCreateH (n := n) (source := source) (P := Unit)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup tag hmac)
        checks representation created selected pairs publicKey challenge) +
        (fun query => platformWorkH (n := n) (source := source) (KemSK := Unit)
          (RegistrationNativePlatformConcreteSource.writer (Platform := Unit) (E := Unit) (fun _ => pure (.Ok ())) query))) :=
    funext (fun query => by cases query <;> rfl)
  rw [handlers]
  exact bundle_body_program
    (trustedCreateH (n := n) (source := source) (P := Unit)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup tag hmac)
      checks representation created selected pairs publicKey challenge)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac) index

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_body_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_body_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_tagged_body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_tagged_body
