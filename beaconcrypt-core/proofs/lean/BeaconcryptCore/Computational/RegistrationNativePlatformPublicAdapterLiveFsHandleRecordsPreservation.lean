-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsLowInvariant
/-! Every ordinary view query is an actual low record or oversized-send route. Both direct and transported executions preserve the same actual opaque state invariant; observation transport changes no reached state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VQuery tau)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I E : Type} {base : OracleSpec I}

theorem ordinary_shape (query : VQuery) (belongs : queryClass query = .ordinary) :
    ∃ parsed low, query = .low parsed low := by
  cases query with
  | view | read transcript request | kem handle => cases belongs
  | low parsed low => exact ⟨parsed, low, rfl⟩

variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

theorem ordinary_presH : ∀ root query state, queryClass query = .ordinary → InvW cfg.setup.hmac state →
    ∀ result ∈ support (simulateQ (cells cfg root) ((wordH cfg index target query).run state)),
      InvW cfg.setup.hmac result.2 := by
  intro root query state belongs prior result supported
  obtain ⟨parsed, low, rfl⟩ := ordinary_shape query belongs
  exact low_ordinary_inv_simulated cfg index (cells cfg root) parsed low belongs state result prior supported

theorem ordinary_presB : ∀ root query state, queryClass query = .ordinary → InvW cfg.setup.hmac state →
    ∀ result ∈ support (simulateQ (cells cfg root)
      ((simulateQ (wordH cfg index target) (tau (interp cfg root) query)).run state)),
      InvW cfg.setup.hmac result.2 := by
  intro root query state belongs prior result supported
  obtain ⟨parsed, low, rfl⟩ := ordinary_shape query belongs
  simp only [tau, simulateQ_map, simulateQ_spec_query, wordH, StateT.run_map, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact low_ordinary_inv_simulated cfg index (cells cfg root) parsed low belongs state actual prior first

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.ordinary_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.ordinary_shape
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.ordinary_presH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.ordinary_presH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.ordinary_presB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.ordinary_presB
