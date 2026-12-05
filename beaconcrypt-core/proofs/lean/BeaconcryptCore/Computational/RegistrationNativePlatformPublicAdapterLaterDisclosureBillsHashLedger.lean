-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsProgramBill
/-! Expanding the source-derived actual environment Frame over the original fourteen public coordinates gives the archival dc5 hash ledger. The original conservative startup unit is retained in the first-phase envelope; no callback coefficient is imported without the checked source count. -/
open CoreModels Aeneas OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open PqxdhDeploymentInterface (Budget FreshBounds)
/-- The archival dc5 first-phase hash allowance at the original public budget coordinates. -/
def firstHash (budget : Budget) : Nat :=
  1 + budget.create + 4 * budget.bundle + 4 * budget.accept + 20 * budget.build + 4 * budget.finish +
    2 * budget.hash + budget.sends + budget.receives
/-- The exact hash component of the checked first gated CTX bill follows from the actual callback ledger and metadata transport budget. -/
theorem gated_bill_hash (budget : Budget) (bounds : FreshBounds)
    (qKeygen qPacket qRegistration qEncap qPeer qSign qBytes : Nat) :
    gatedBill budget bounds qKeygen qPacket qRegistration qEncap qPeer qSign qBytes .hash =
      budget.create + 4 * budget.bundle + 4 * budget.accept + 20 * budget.build + 4 * budget.finish +
        2 * budget.hash + budget.sends + budget.receives := by
  simp [gatedBill, PqxdhRecordLiftCtxBills.effectBill, PqxdhRecordLiftCtxProgramBounds.operationBill,
    PqxdhRecordLiftCtxProgramBounds.lookupCost, PqxdhRecordLiftCtxProgramBounds.openingCost,
    PqxdhRecordLiftCtxProgramBounds.sealingCost,
    RegistrationNativePlatformGatedNativeEffectBounds.effectBudget, LedgerEffect, LedgerHash,
    RegistrationNativeEntropyBounds.budget, Budget.cap, PqxdhRecordLiftBudget.directCost,
    RegistrationNativePlatformGatedEffectBounds.reserveCost, Fin.sum_univ_succ]
  omega
/-- The required first-phase hash allowance is precisely the checked gated bill plus the original conservative startup unit. -/
theorem first_hash_eq_gated (budget : Budget) (bounds : FreshBounds)
    (qKeygen qPacket qRegistration qEncap qPeer qSign qBytes : Nat) :
    firstHash budget = 1 + gatedBill budget bounds qKeygen qPacket qRegistration qEncap qPeer qSign qBytes .hash := by
  rw [gated_bill_hash]
  simp only [firstHash]
  omega
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.firstHash' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.firstHash
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.gated_bill_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.gated_bill_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.first_hash_eq_gated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.first_hash_eq_gated
