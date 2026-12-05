-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlOwnershipCreateBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlFixture
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceSourceRuntime
/-! The control Runtime is the original source Runtime built from the actual supplied initial constructor result and the same supplied Prepared value. Its concrete operation dictionaries are the fixture's original dictionaries, with no field-equation or source certificate supplied by a caller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard

/-- The actual same-initial, same-Prepared source Runtime used by the initialized H client. -/
noncomputable def controlRuntime {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit) :=
  letI : PublicWrapperPlatform.CryptoOperations :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.cryptography controlTag controlHmac
  letI : PublicWrapperPlatform.LocalOperations :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.localOperations controlHmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
  RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration controlTag controlHmac)
    initial.created initial.credential controlTarget prepared

/-- The actual cold H projection copies the same initial control, full pin and consumed IDs and starts its reference roster empty. -/
theorem control_cold_image {n : Nat} (initial : RegistrationNativeExperiment.Initial n Unit source) :
    frontendImage (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold (KemSK := Unit)
      (RegistrationNativeKemServerState.project initial.state, ())) =
      ⟨initial.state.server.control, initial.state.server.pin, initial.state.server.consumed, [], ()⟩ := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlRuntime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlRuntime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_cold_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_cold_image
