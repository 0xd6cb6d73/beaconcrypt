-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness
import BeaconcryptCore.Computational.RawCtxChainInitialization
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The FS freshness gate blocks the two actual initialization-label chain outputs in either role. The checked source split is retained alongside the membership result, so message-label handles cannot stand in for the initialization halves. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHalvesGuard
open BeaconcryptCore.Refinement
open RawCtxSourceChainHandles (Chain chainOf)
open RawCtxChainInitialization (initialSend initialReceive)
open PqxdhInitialRatchetComplementarity (serverPending beaconPending)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (Birth)
open RegistrationNativePlatformPublicAdapterLiveFsWitness (blocked)

/-- Both role-specific chains returned by the actual Rust initialization split are excluded by the concrete FS byte gate. -/
theorem actual_initial_split (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (birth : Birth) (position : Nat) (beacon : Bool) :
    pqxdh.split_initial_ratchet_kdf_output
      (RawCtxSourceHkdf.initialResponse source.crypto ⟨birth.root.bytes, ratchet.INITIAL_RATCHET_INFO⟩).bytes
      (if beacon then (beaconPending birth.root.bytes).initialization else (serverPending birth.root.bytes).initialization) =
      ok ⟨chainOf source id (initialSend beacon (.root birth.root)),
        chainOf source id (initialReceive beacon (.root birth.root))⟩ ∧
    chainOf source id (initialSend beacon (.root birth.root)) ∈ blocked source birth position ∧
    chainOf source id (initialReceive beacon (.root birth.root)) ∈ blocked source birth position := by
  refine ⟨RawCtxChainInitialization.initial_split source id beacon (.root birth.root), ?_⟩
  obtain ⟨_, first, second⟩ := RegistrationNativePlatformPublicAdapterLiveFsWitness.initial_blocked source birth position
  cases beacon <;> simp_all only [initialSend, initialReceive, Bool.false_eq_true, ite_false, ite_true, and_self]

#guard_full_output_values actual_initial_split includes [
  RawCtxChainInitialization.initial_split,
  RegistrationNativePlatformPublicAdapterLiveFsWitness.initial_blocked,
  pqxdh.split_initial_ratchet_kdf_output,
  RawCtxSourceHkdf.initialResponse]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHalvesGuard

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHalvesGuard.actual_initial_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHalvesGuard.actual_initial_split
