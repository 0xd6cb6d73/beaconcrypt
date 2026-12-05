-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupSuccess
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupReplay
/-! The additive KEM reply tag does not alter the actual cold constructor, which samples its original Ed identity and ML credential before any encapsulation. Every supported native startup retains genuine empty owner/session/replay state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedStartup
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (ensureInit)
variable {n : Nat} (sharedTag : RootOutput) (hmac : HmacSha512)

/-- The full cold source tree preserves every original seed, ROM-pin draw and World field. -/
theorem native :
    RegistrationNativeExperiment.start (n := n)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac) source ensureInit 0 0#u64 =
    RegistrationNativeExperiment.start
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac) source ensureInit 0 0#u64 := by
  rfl

/-- Every supported cold result is internally generated and has no established owner, token or consumed identifier. -/
theorem supported (outcome : Option (RegistrationNativeExperiment.Initial n Unit source))
    (present : outcome ∈ support (RegistrationNativeExperiment.start (n := n)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac) source ensureInit 0 0#u64)) :
    ∃ initial, outcome = some initial ∧ initial.credential = credential ∧ initial.state.beacons = [] ∧
      initial.state.pool = PqxdhLiveKemBirth.empty ∧ initial.state.server.sessions = [] ∧ initial.state.server.consumed = [] := by
  rw [native] at present
  obtain ⟨initial, normal, owned, owners, pool, sessions⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupSuccess.startup hmac outcome present
  obtain ⟨other, returned, consumed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupReplay.startup hmac outcome present
  have same := Option.some.inj (returned.symm.trans normal)
  cases same
  exact ⟨initial, normal, owned, owners, pool, sessions, consumed⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedStartup
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedStartup.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedStartup.native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedStartup.supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedStartup.supported
