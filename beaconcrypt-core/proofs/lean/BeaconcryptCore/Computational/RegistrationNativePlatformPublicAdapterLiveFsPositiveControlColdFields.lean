-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPublication
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlStartup
/-! The same actual attached physical packet determines its own Ready and all original cold frontend fields. Naming that Ready preserves the chosen original startup seed while deriving empty consumed IDs, empty sessions, the configured full pin and empty owner roster internally. -/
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
variable {n : Nat}
local notation "raw" => RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.generator view () 0 0#u64 ()

/-- The specified actual packet Ready has all original cold ownership and complete pin fields, with no caller emptiness promise. -/
theorem control_ready_fields :
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
    ∀ (packet : {value // value ∈ support raw})
      (ready : AdapterServerConstructorInitialized.Ready n Unit Unit source),
      packet.val.1.ready = some ready →
      ready.initial.credential = credential ∧ ready.initial.state.beacons = [] ∧
      ready.initial.state.server.sessions = [] ∧ ready.initial.state.server.consumed = [] ∧
      ready.initial.state.server.control = ⟨0#u64⟩ ∧
      ready.initial.state.server.pin.public_key = credential.publicKey ∧
      RegistrationNativeServerPinCached.Configured ready.initial.state.server.pin
        ⟨ready.initial.created.server.server.identity, ready.initial.created.server.server.metadata.sender⟩
        ready.initial.credential.publicKey := by
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
  intro packet ready returned
  obtain ⟨current, currentReturned, owned, owners, _pool, sessions, consumed, counter, pinKey, configured, _world⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.fields controlTag controlHmac packet
  have same : current = ready := Option.some.inj (currentReturned.symm.trans returned)
  subst current
  exact ⟨owned, owners, sessions, consumed, counter, pinKey, configured⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_ready_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_ready_fields
