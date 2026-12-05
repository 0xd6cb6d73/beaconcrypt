-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget
/-! Ordinary Beacon-send authentication belongs to its literal earlier Finish callback and pinned response ML key. Its signing-authority inventory includes the immutable Server credential when it matches that pin. Beacon owners no longer carry ML credentials. The response source performs no Server Ed signature verification, so no Ed-before-Finish signing gate is added. All Ed/DH raw values and aliases remain subject to the separate all-history material reconstruction check. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconAuthorities
open RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness (Target)
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

noncomputable def beacon (_setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (credential : RegistrationNativeMldsa.Credential source) (current : RegistrationNativeExperiment.State n KemSK source)
    (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon) (callback position : Nat) : Target source :=
  ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput (.beacon initial completed) position,
    callback, [], RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.ml credential current initial.agreement.binding.server_pin.public_key⟩

/-- The protected actual directional input comes from the literal Beacon initializer; the Finish ordinal and pinned ML key are retained, with no invented Ed authentication cut. -/
theorem descriptor (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (credential : RegistrationNativeMldsa.Credential source) (current : RegistrationNativeExperiment.State n KemSK source)
    (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon) (callback position : Nat) :
    (beacon setup credential current initial completed callback position).input =
      RawCtxSourceLineagePositions.inputAt (.initialSecond (.root initial.agreement.root)) position ∧
    (beacon setup credential current initial completed callback position).authenticated = callback ∧
    (beacon setup credential current initial completed callback position).edAuthorities = [] := ⟨rfl, rfl, rfl⟩

/-- Every actual matching ML secret is retained without a key injectivity or enrollment condition. -/
theorem ml_iff (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (credential : RegistrationNativeMldsa.Credential source) (current : RegistrationNativeExperiment.State n KemSK source)
    (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon) (callback position : Nat) (secret : source.SigningKey) :
    secret ∈ (beacon setup credential current initial completed callback position).mlAuthorities ↔
      ∃ actual ∈ RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.credentials credential current,
        actual.publicKey = initial.agreement.binding.server_pin.public_key ∧ actual.secret = secret :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.ml_iff credential current initial.agreement.binding.server_pin.public_key secret

/-- The immutable actual Server credential is included whenever this literal source pin selects it. -/
theorem server_ml (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (credential : RegistrationNativeMldsa.Credential source) (current : RegistrationNativeExperiment.State n KemSK source)
    (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon) (callback position : Nat)
    (matching : credential.publicKey = initial.agreement.binding.server_pin.public_key) :
    credential.secret ∈ (beacon setup credential current initial completed callback position).mlAuthorities :=
  (ml_iff setup credential current initial completed callback position credential.secret).mpr
    ⟨credential, List.mem_cons_self, matching, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconAuthorities

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconAuthorities.descriptor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconAuthorities.descriptor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconAuthorities.ml_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconAuthorities.ml_iff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconAuthorities.server_ml' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconAuthorities.server_ml
