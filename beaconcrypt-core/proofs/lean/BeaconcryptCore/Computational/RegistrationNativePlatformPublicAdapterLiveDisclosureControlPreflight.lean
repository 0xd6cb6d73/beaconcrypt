-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformCompletionSdk
import BeaconcryptCore.Computational.TransportSizingBridge
/-! The complete source response-size gate admits the one-byte control application for every actual identifier, using the current exact source sizing bridge and full ML signature overhead. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPreflight
open BeaconcryptCore.Refinement

/-- One byte plus the complete original response overhead fits the real source preflight, even for a full-width identifier. -/
theorem one (application : Slice U8) (length : application.val.length = 1) (identifier : U64) :
    RegistrationServerSdkSource.preflight application identifier = true := by
  have small : CborSizing.responseLen (application.len.val + 88) identifier.val ≤ 33_554_432 := by
    change CborSizing.responseLen (application.val.length + 88) identifier.val ≤ 33_554_432
    rw [length]
    change 1253 + CborSizing.argumentLen identifier.val + 3312 ≤ 33_554_432
    have bound := (CborSizing.argumentLen_bounds identifier.val).2
    omega
  obtain ⟨reply, actual, sized⟩ := TransportSizingBridge.registration_response_len_exact application.len identifier
  cases reply with
  | none =>
    simp only [Transport.absLength, Transport.messageCap, ite_eq_left small, reduceCtorEq] at sized
  | some capacity =>
    simp only [RegistrationServerSdkSource.preflight, actual]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPreflight
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPreflight.one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPreflight.one
