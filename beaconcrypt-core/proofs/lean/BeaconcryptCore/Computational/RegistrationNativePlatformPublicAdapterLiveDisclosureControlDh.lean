-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.PqxdhServerAuthWitnessDh
/-! A finite functional control family masks its public scalar representation while retaining the existing symmetric nonzero two-preimage agreement. This is deliberately insecure control material and asserts no small cryptographic advantage or positive source freshness. No production primitive assumption or source wrapper is changed. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh
open PqxdhSecretInputKdf PqxdhJointIdentity PqxdhJointGapDh
open PqxdhServerAuthWitnessDh

noncomputable def mask : RootOutput := wordEncoding.symm (fun _ => true)

noncomputable def publicWord (scalar : RootOutput) : RootOutput := agreement scalar mask

noncomputable def publicKey (secret : Pqxdh.Bytes) : Pqxdh.Bytes := (publicWord (normalize secret)).toList

/-- The actual public representation retains the existing forced nonzero bit. -/
theorem public_nonzero (scalar : RootOutput) : publicWord scalar ≠ zeroDh := agreement_nonzero scalar mask

/-- This finite public map has its exact marked output bit, independently of secret bytes. -/
theorem public_bit (scalar : RootOutput) : wordEncoding (publicWord scalar) 0 = true := by
  simp only [publicWord, agreement, Equiv.apply_symm_apply, marked, ite_true]

/-- A control secret with the opposite marked bit is byte-distinct from its public word. -/
theorem public_ne (scalar : RootOutput) (hidden : wordEncoding scalar 0 = false) : publicWord scalar ≠ scalar := by
  intro same
  have bit := public_bit scalar
  rw [same, hidden] at bit
  cases bit

/-- The exact joint agreement is symmetric under this public representation, without injectivity. -/
theorem agreement_public_comm (a b : RootOutput) : agreement a (publicWord b) = agreement b (publicWord a) := by
  apply wordEncoding.injective
  simp only [publicWord, agreement, Equiv.apply_symm_apply]
  funext i
  by_cases atZero : i = 0
  · simp only [marked, atZero, ite_true]
  · simp only [marked, atZero, ite_false]
    cases wordEncoding a i <;> cases wordEncoding b i <;> cases wordEncoding mask i <;> rfl

/-- Arbitrary raw inputs obey the original concrete-source DH commutation law. -/
theorem raw_comm (a b : Pqxdh.Bytes) : rawAgreement a (publicKey b) = rawAgreement b (publicKey a) := by
  unfold rawAgreement publicKey
  rw [normalize_word, normalize_word, agreement_public_comm]

/-- Normalized source public words preserve all bytes through the existing 32-byte parser. -/
theorem normalized_public (scalar : RootOutput) : normalize (publicKey scalar.toList) = publicWord scalar := by
  unfold publicKey
  rw [normalize_word, normalize_word]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.public_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.public_nonzero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.public_bit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.public_bit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.public_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.public_ne

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.agreement_public_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.agreement_public_comm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.raw_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.raw_comm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.normalized_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.normalized_public
