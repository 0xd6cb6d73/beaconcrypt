-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRootBirth
import BeaconcryptCore.Computational.RegistrationNativeInitializerFields
/-! The actual fixed-source registration initializer installs the same two-direction opaque kernel. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialActual
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhCorrelatedExpand PqxdhCorrelatedExtractFamily
open RegistrationNativePlatformPublicAdapterLiveFsCellKernel (nativeKernel)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge (initialKernel initial_native)

/-- The exact actual initializer output, under its distinct initial-domain label. -/
noncomputable def sourceOutput (source : FixedHkdfSha512NoSaltSource) (request : RawCtxInitializedKdfFamily.InitialRequest) : HmacBlock :=
  initialPrefix (productionStream source.crypto (RawCtxKdfRequestTable.initialAddress ⟨request.2, ratchet.INITIAL_RATCHET_INFO⟩))

/-- Both actual native initialization roles and both selected-half orientations use this same original 64-byte output and opaque kernel. -/
theorem source_native (source : FixedHkdfSha512NoSaltSource) (request : RawCtxInitializedKdfFamily.InitialRequest) (second : Bool) :
    RawCtxInitializedKdfFamily.initialReply source request =
      .ok (nativeKernel source (RawCtxInitialChildSecrecy.parts second (sourceOutput source request)).2 []
        (initialKernel second request.1 (RawCtxInitialChildSecrecy.parts second (sourceOutput source request)).1)) := by
  rw [← RawCtxInitializedKdfFamily.initial_projection, ← RawCtxSelectedInitialConstructor.full_prefix]
  have actual := initial_native source request second
    (RawCtxInitialChildSecrecy.parts second (sourceOutput source request)).1
    (RawCtxInitialChildSecrecy.parts second (sourceOutput source request)).2
  rw [RawCtxInitialSentinelSampler.join_parts] at actual
  exact actual

/-- The actual admitted Server callback resumes the same opaque initialized kernel at its consumed agreement root. -/
theorem server_admission (source : FixedHkdfSha512NoSaltSource)
    (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin) (availability : pqxdh.KeyIdAvailability)
    (agreement : agreement.ServerAgreement) (application : Slice U8) (initial : registration.ServerInitialKdf)
    (began : BeaconcryptCore.Refinement.RegistrationAd.ServerAdmission control pin availability agreement application initial)
    (second : Bool) :
    pqxdh.concrete.resume_initial_ratchet_kdf initial.pending
      (RawCtxSourceHkdf.initialResponse source.crypto ⟨agreement.root.bytes, ratchet.INITIAL_RATCHET_INFO⟩) =
      .ok (nativeKernel source (RawCtxInitialChildSecrecy.parts second (sourceOutput source (false, agreement.root.bytes))).2 []
        (initialKernel second false (RawCtxInitialChildSecrecy.parts second (sourceOutput source (false, agreement.root.bytes))).1)) := by
  have actual := source_native source (false, agreement.root.bytes) second
  simp only [RawCtxInitializedKdfFamily.initialReply, Bool.false_eq_true, ite_false,
    BeaconcryptCore.Refinement.PqxdhConcreteSession.initializeServer_eq] at actual
  rw [RegistrationSeedKernel.server_pending control pin availability agreement application initial began]
  exact actual

/-- The actual Beacon completion resumes the opposite-role initializer at its consumed agreement root. -/
theorem beacon_admission (source : FixedHkdfSha512NoSaltSource)
    (agreement : agreement.BeaconAgreement) (initial : registration.BeaconInitialKdf)
    (began : registration.begin_beacon_completion agreement = .ok initial) (second : Bool) :
    pqxdh.concrete.resume_initial_ratchet_kdf initial.pending
      (RawCtxSourceHkdf.initialResponse source.crypto ⟨agreement.root.bytes, ratchet.INITIAL_RATCHET_INFO⟩) =
      .ok (nativeKernel source (RawCtxInitialChildSecrecy.parts second (sourceOutput source (true, agreement.root.bytes))).2 []
        (initialKernel second true (RawCtxInitialChildSecrecy.parts second (sourceOutput source (true, agreement.root.bytes))).1)) := by
  have actual := source_native source (true, agreement.root.bytes) second
  simp only [RawCtxInitializedKdfFamily.initialReply, ite_true,
    BeaconcryptCore.Refinement.PqxdhConcreteSession.initializeBeacon_eq] at actual
  rw [(RegistrationNativeInitializerFields.beacon agreement initial began).2.1]
  exact actual

#guard_full_output_values beacon_admission includes [source_native, RegistrationNativeInitializerFields.beacon]
#guard_full_output_values server_admission includes [source_native, RegistrationSeedKernel.server_pending]
#guard_full_output_values source_native includes [RawCtxInitializedKdfFamily.initial_projection,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.initial_native]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialActual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialActual.sourceOutput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialActual.sourceOutput

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialActual.source_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialActual.source_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialActual.server_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialActual.server_admission

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialActual.beacon_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialActual.beacon_admission
