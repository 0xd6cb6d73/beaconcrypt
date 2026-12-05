-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationNativeSupport
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationControl
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationVacancy
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedStartup
import BeaconcryptCore.Computational.RegistrationNativeServerPinCached
/-! The additive tagged control's literal caller-RNG cold constructor succeeds with its generated native state. The initial counter, empty stores and shared pin receipt are derived from that same supported source packet. This is functional initialization, not freshness or secrecy. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (generator sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (ensureInit objects serverEd beaconStandard serverStandard)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalGenerators originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup originalCrypto)
open PqxdhSecretInputKdf (RootOutput HmacSha512)
attribute [local instance] material platform allocator ed sealing originalGenerators beaconStandard serverStandard
variable {n : Nat} (sharedTag : RootOutput) (hmac : HmacSha512)
local notation "raw" => RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n) (setup sharedTag hmac) generator view () 0 0#u64 ()

/-- Every actual cold source packet contains its genuine Ready state; failure is excluded by the original checked constructor operations. -/
theorem ready :
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ packet : {value // value ∈ support raw},
    ∃ current, packet.val.1.ready = some current ∧ current.initial.credential = credential ∧
      current.initial.state.beacons = [] ∧ current.initial.state.pool = PqxdhLiveKemBirth.empty ∧
      current.initial.state.server.sessions = [] ∧ current.initial.state.server.consumed = [] := by
  let := originalCrypto sharedTag hmac
  let := originalLocal hmac
  intro packet
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationNativeSupport.supported
    (setup sharedTag hmac) generator view views objects ensureInit (serverEd hmac)
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.ml (fun _ => rfl) (fun _ => rfl)
    () 0 0#u64 () packet
  obtain ⟨initial, normal, owned, owners, pool, sessions, consumed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedStartup.supported sharedTag hmac _ actual
  cases returned : packet.val.1.ready with
  | none => simp only [AdapterServerConstructorRunner.nativeView, returned, Option.map_none] at normal; cases normal
  | some current =>
    have same : current.initial = initial := by
      simpa only [AdapterServerConstructorRunner.nativeView, returned, Option.map_some, Option.some.injEq] using normal
    exact ⟨current, rfl, same.symm ▸ owned, same.symm ▸ owners, same.symm ▸ pool, same.symm ▸ sessions, same.symm ▸ consumed⟩

/-- The same actual cold packet provides the live counter, whole empty peer store and configured complete pin needed by later actual Build. -/
theorem fields :
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ packet : {value // value ∈ support raw},
    ∃ current, packet.val.1.ready = some current ∧ current.initial.credential = credential ∧
      current.initial.state.beacons = [] ∧ current.initial.state.pool = PqxdhLiveKemBirth.empty ∧
      current.initial.state.server.sessions = [] ∧ current.initial.state.server.consumed = [] ∧
      current.initial.state.server.control = ⟨0#u64⟩ ∧
      current.initial.state.server.pin.public_key = credential.publicKey ∧
      RegistrationNativeServerPinCached.Configured current.initial.state.server.pin
        ⟨current.initial.created.server.server.identity, current.initial.created.server.server.metadata.sender⟩
        current.initial.credential.publicKey ∧
      ∃ selected, current.initial.state.server.world.world.1.server = some selected ∧
        (∀ key, selected.records.server.peers key = none) ∧ ∀ key, views.peer current.stored.known_ids key = none := by
  let := originalCrypto sharedTag hmac
  let := originalLocal hmac
  intro packet
  obtain ⟨current, returned, owned, owners, pool, sessions, consumed⟩ := ready sharedTag hmac packet
  have native := RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationNativeSupport.ready
    (setup sharedTag hmac) generator view views objects ensureInit (serverEd hmac)
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.ml (fun _ => rfl) (fun _ => rfl)
    () 0 0#u64 () packet current returned
  have counter := RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationControl.initialized
    (setup sharedTag hmac) generator view views objects ensureInit (serverEd hmac)
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.ml (fun _ => rfl) (fun _ => rfl)
    () 0 0#u64 () packet current returned
  have peers := RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationVacancy.initialized
    (setup sharedTag hmac) generator view views objects ensureInit (serverEd hmac)
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.ml (fun _ => rfl) (fun _ => rfl)
    () 0 0#u64 () packet current returned
  have cached := RegistrationNativeServerPinCached.start_fields (setup sharedTag hmac) ensureInit 0 0#u64 current.initial native
  have matching := (RegistrationNativeServerPinStartup.start_pin (setup sharedTag hmac) source ensureInit 0 0#u64 current.initial native).2
  exact ⟨current, returned, owned, owners, pool, sessions, consumed, counter, matching.trans (congrArg (fun value => value.publicKey) owned), cached, peers⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.ready
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.fields
