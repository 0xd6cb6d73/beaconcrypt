-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicWorldBills
/-! Conservative source-tree coin bills combine independently proved primitive coin and administration allowances. Each administrative request receives the persistent seed's sixty-four-byte allowance; external platform uniform queries retain unit weight. -/
open CoreModels Aeneas OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills
open PqxdhRecordLiftInterface (EnvEffects effectKind)
open PqxdhRecordLiftCtxProgramBounds (Weighted)
variable {n : Nat} {I A KemSK : Type} {spec : OracleSpec I}

/-- Multiplying a literal query cost scales its complete adaptive budget by the same coefficient. -/
theorem scale (coefficient : Nat) (cost : spec.Domain → Nat) (work : OracleComp spec A) (cap : Nat)
    (bounded : Weighted cost work cap) :
    Weighted (fun query => coefficient * cost query) work (coefficient * cap) := by
  apply OracleComp.IsQueryBound.proj (fun current => coefficient * current) (h := bounded)
  · intro query current allowed
    exact Nat.mul_le_mul_left coefficient allowed
  · intro query current allowed
    simp only [Nat.mul_sub_left_distrib]

/-- The actual weighted saved-World effect bill is exactly one per source coin and sixty-four per administrative request. -/
theorem effect_expansion (query : (EnvEffects n).Domain) :
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.effectBill query =
      (if effectKind query = .coin then 1 else 0) + 64 * (if effectKind query = .administrative then 1 else 0) := by
  cases kind : effectKind query <;> simp [RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.effectBill, kind]

noncomputable def native (qSign qKem : Nat) (query : (RegistrationNativePlatformPublicFrontend.Spec n KemSK).Domain) : Nat :=
  RegistrationNativePlatformPublicWorldBills.nativeBill (n := n) (KemSK := KemSK) qSign qKem .coin query +
    64 * RegistrationNativePlatformPublicWorldBills.nativeBill (n := n) (KemSK := KemSK) qSign qKem .administrative query +
      if RegistrationNativePlatformPublicExternalLocal.IsExternal query then 1 else 0

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.scale' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.scale

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.effect_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.effect_expansion
