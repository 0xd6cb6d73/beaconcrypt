-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformRecordBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformConcreteEntropyFrame

/-! Exact expansion of the existing conservative validation bill. This is a resource identity, not a new security bound. -/

open CoreModels Aeneas OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicBoundLedger

open PqxdhDeploymentInterface (Budget FreshBounds)

theorem target_count (budget : Budget) :
    budget.targets = budget.accept * (budget.create + 1) := rfl

/-- The current enumeration remains rectangular; this identity removes no selection factor. -/
theorem rectangular_hops (budget : Budget) :
    PqxdhRecordLiftIdeal.hops (budget.build + budget.finish) budget =
      2 * (budget.build + budget.finish) * (budget.sends + 51 * budget.receives) := by
  simp [PqxdhRecordLiftIdeal.hops, PqxdhRecordLiftIdeal.positions,
    Nat.mul_assoc, Nat.mul_comm]

/-- Exact numerator of the smaller diagnostic at equal aggregate caps. -/
theorem equal_smaller_numerator (q : Nat) :
    (q * (q + 1)) * (2 * (q + q) * (q + 51 * q)) * (q + q) =
      416 * q ^ 4 * (q + 1) := by
  ring

theorem equal_hashes (q : Nat) :
    1 + q + 4 * q + 4 * q + 20 * q + 4 * q + 2 * q + q + q = 37 * q + 1 := by
  omega

/-- The actual whole-prefix hash bill used by the current public security reductions. -/
def validationHashes (bounds : FreshBounds) (budget : Budget)
    (qGenerate qSign qKem samplerCoins reserveCoins constructorCoins mlCoins : Nat)
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps) : Nat :=
  RegistrationNativePlatformG3UniformRecordBounds.bill bounds budget samplerCoins
    (RegistrationNativePlatformConcreteEntropyFrame.allowance qGenerate qSign qKem caps)
    reserveCoins constructorCoins mlCoins .hash

/-- Startup, rejected commands, the extra direct-hash allowance and record work all remain in the conservative validation bill. -/
theorem validationHashes_expansion (bounds : FreshBounds) (budget : Budget)
    (qGenerate qSign qKem samplerCoins reserveCoins constructorCoins mlCoins : Nat)
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps) :
    validationHashes bounds budget qGenerate qSign qKem samplerCoins reserveCoins constructorCoins mlCoins caps =
      1 + budget.create + 4 * budget.bundle + 4 * budget.accept + 20 * budget.build +
        4 * budget.finish + 2 * budget.hash + budget.sends + budget.receives := by
  simp [validationHashes, RegistrationNativePlatformG3UniformRecordBounds.bill,
    PqxdhRecordLiftCtxBills.effectBill, RegistrationNativePlatformSelectiveReferenceBills.programBill,
    RegistrationNativePlatformSelectiveReferenceBills.effectTotal,
    RegistrationNativeSelectiveRecordStartup.startupCost,
    RegistrationNativePlatformGatedNativeEffectBounds.effectBudget,
    PqxdhRecordLiftBudget.directCost, RegistrationNativeEntropyBounds.budget,
    RegistrationNativePlatformGatedEffectBounds.reserveCost,
    RegistrationNativePlatformConcreteEntropyFrame.allowance,
    RegistrationNativePlatformConcreteWorldFrame.cost,
    RegistrationNativePlatformPublicNativeCaps.cost,
    RegistrationNativePrimitiveCosts.coinCost, RegistrationNativePublicationCosts.hashCost,
    RegistrationNativeCreateCosts.createBill, RegistrationNativeCreateCosts.prepareBill,
    RegistrationNativeCreateCosts.administrativeCost,
    RegistrationNativeBundleCosts.bundleBill, RegistrationNativeBundleCosts.outgoingCost,
    RegistrationNativePlatformPublicNativeAccept.acceptBill,
    RegistrationNativePlatformNativeFrontendBills.buildCost,
    RegistrationNativePlatformNativeFrontendBills.branchCost,
    RegistrationNativePlatformNativeFrontendBills.publicationCost,
    RegistrationNativeBuildCosts.adminCost,
    RegistrationNativePlatformBeaconMaterialBills.finishBill,
    RegistrationNativePlatformBeaconMaterialBills.completeBill,
    RegistrationNativePlatformBeaconMaterialBills.recordBill,
    PqxdhRecordLiftCtxProgramBounds.operationBill,
    PqxdhRecordLiftCtxProgramBounds.lookupCost, PqxdhRecordLiftCtxProgramBounds.sealingCost,
    PqxdhRecordLiftCtxProgramBounds.openingCost, Budget.cap, Fin.sum_univ_succ,
    Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicBoundLedger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicBoundLedger.target_count' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicBoundLedger.target_count

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicBoundLedger.rectangular_hops' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicBoundLedger.rectangular_hops

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicBoundLedger.equal_smaller_numerator' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicBoundLedger.equal_smaller_numerator

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicBoundLedger.equal_hashes' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicBoundLedger.equal_hashes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicBoundLedger.validationHashes_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicBoundLedger.validationHashes_expansion
