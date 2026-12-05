-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient
/-! The initial-payload interface retains the original fourteen budget coordinates but exposes no ordinary test or fresh command. Its literal compiled native client therefore has zero calls in those two classes, independently of their unused public caps. This prevents double-billing both record handles through the general secrecy compiler's rectangular class allowance. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Spec queryClass Respects)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor compile)
open PqxdhDeploymentInterface (Budget)
variable {A : Type}

def budget (original : Budget) : Budget := { original with test := 0, fresh := 0 }

/-- Every actual initial-payload query has an original production class below the two ordinary secrecy commands. -/
theorem class_lt (query : Spec.Domain) : (queryClass query).val < 12 := by
  rcases query with (coin | command) | challenge
  · change 0 < 12; decide
  · cases command <;> first | exact (by decide : 1 < 12) | exact (by decide : 2 < 12) | exact (by decide : 3 < 12) | exact (by decide : 4 < 12) | exact (by decide : 5 < 12) | exact (by decide : 6 < 12) | exact (by decide : 7 < 12) | exact (by decide : 8 < 12) | exact (by decide : 9 < 12) | exact (by decide : 10 < 12) | exact (by decide : 11 < 12)
  · cases challenge; change 4 < 12; decide

/-- The unused classes are zeroed without changing any original production cap. -/
theorem cap (original : Budget) (kind : Fin 14) :
    (budget original).cap kind = if kind.val < 12 then original.cap kind else 0 := by
  fin_cases kind <;> rfl

/-- Zeroing unavailable command classes preserves every initial-payload adversary budget. -/
theorem respects (original : Budget) (work : OracleComp Spec A) (bounded : Respects original work) :
    Respects (budget original) work := by
  intro kind
  rw [cap]
  by_cases production : kind.val < 12
  · simpa only [production, ite_true] using bounded kind
  · simp only [production, ite_false]
    apply OracleComp.IsQueryBoundP.of_imp _ (isQueryBoundP_false work 0)
    intro query counted
    have actual := class_lt query
    rw [counted] at actual
    exact (production actual).elim

/-- The literal monitor compiler has zero ordinary test/fresh queries and the unchanged production budgets, for both challenge bits and every incoming monitor. -/
theorem native (original : Budget) (bit : Bool) (work : OracleComp Spec A)
    (bounded : Respects original work) (before : Monitor) :
    RegistrationNativeInterface.Respects (budget original) (compile bit work before) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile_bound (budget original) bit work
    (respects original work bounded) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.class_lt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.class_lt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.cap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.respects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.respects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.native
