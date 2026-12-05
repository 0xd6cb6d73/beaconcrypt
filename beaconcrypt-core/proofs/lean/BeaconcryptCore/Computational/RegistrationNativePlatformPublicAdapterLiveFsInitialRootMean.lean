-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRootHop
/-! The original uniform Boolean query averages each actual per-bit loss with weight one half. Infinite-loss values are retained in ENNReal without a finiteness assumption. -/
open OracleComp OracleSpec ENNReal
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot

/-- Each original uniform Boolean outcome has mass one half. -/
theorem bit_mass (bit : Bool) : Pr{let selected ← $ᵗ Bool}[selected = bit] = (2 : ENNReal)⁻¹ := by
  simpa using SampleableType.prEvent_uniformSample_eq_singleton bit

/-- The original uniform-bit expectation is exactly the prescribed finite bit mean. -/
theorem bit_mean (loss : Bool → ENNReal) :
    (∑' bit, Pr{let selected ← $ᵗ Bool}[selected = bit] * loss bit) =
      (2 : ENNReal)⁻¹ * ∑ bit, loss bit := by
  simp only [bit_mass, tsum_fintype, Finset.mul_sum]

#guard_full_output_values bit_mass includes [SampleableType.prEvent_uniformSample_eq_singleton]
#guard_full_output_values bit_mean includes [bit_mass]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.bit_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.bit_mass
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.bit_mean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.bit_mean
