-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesKem
/-! The complete frame class preserves the original opaque invariant on both handle and byte-shaped requests. Its syntax selects only view, pool disclosure and the five literal low operations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

theorem frames_presH : ∀ root query before, queryClass query = .frames → InvW cfg.setup.hmac before →
    ∀ result ∈ support (simulateQ (cells cfg root) ((wordH cfg index target query).run before)),
      InvW cfg.setup.hmac result.2 := by
  intro root query before belongs prior result supported
  cases query with
  | view => exact view_inv cfg root before result prior supported
  | low parsed query =>
      exact low_frame_inv cfg index parsed query belongs before result prior
        (PqxdhDeploymentEnvironment.support_simulateQ_subset (cells cfg root) _ supported)
  | read transcript request => cases belongs
  | kem handle => exact kem_inv cfg root handle before result prior supported

theorem frames_presB : ∀ root query before, queryClass query = .frames → InvW cfg.setup.hmac before →
    ∀ result ∈ support (simulateQ (cells cfg root)
      ((simulateQ (wordH cfg index target) (tau (interp cfg root) query)).run before)),
      InvW cfg.setup.hmac result.2 := by
  intro root query before belongs prior result supported
  cases query with
  | view =>
      simp only [tau, simulateQ_map, simulateQ_spec_query, StateT.run_map, simulateQ_map, support_map] at supported
      obtain ⟨actual, reached, rfl⟩ := supported
      exact view_inv cfg root before actual prior reached
  | low parsed query =>
      simp only [tau, simulateQ_map, simulateQ_spec_query, StateT.run_map, simulateQ_map, support_map] at supported
      obtain ⟨actual, reached, rfl⟩ := supported
      exact frames_presH cfg index target root (.low parsed query) before belongs prior actual reached
  | read transcript request => cases belongs
  | kem handle =>
      simp only [tau, simulateQ_spec_query] at supported
      exact kem_inv cfg root handle before result prior supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.frames_presH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.frames_presH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.frames_presB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.frames_presB
