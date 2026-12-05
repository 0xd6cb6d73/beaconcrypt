-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile
/-! The literal initial-payload client uses the original fourteen budget coordinates and no ordinary test/fresh command. Expanding its public hash bill therefore counts each actual production record once. The conservative whole-prefix envelope retains startup and the original extra direct-hash charge. -/
open CoreModels Aeneas OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashBudget
open PqxdhDeploymentInterface (Budget FreshBounds)

def allowance (qGenerate qSign qKem : Nat) (bounds : FreshBounds) (budget : Budget) : Nat :=
  ∑ tag, RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendHash.cost qGenerate qSign qKem tag *
    (∑ full, PqxdhDeploymentCompileSecrecy.wrapCost bounds tag full *
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.budget budget).cap full)

def production (budget : Budget) : Nat :=
  budget.create + 4 * budget.bundle + 4 * budget.accept + 20 * budget.build + 4 * budget.finish + budget.hash +
    budget.serverSend + budget.serverRaw + budget.beaconSend + budget.beaconRaw

def envelope (budget : Budget) : Nat :=
  1 + budget.create + 6 * budget.bundle + 4 * budget.accept + 20 * budget.build + 4 * budget.finish +
    2 * budget.hash + budget.sends + budget.receives

/-- Exact source-tree production bill, including every rejected native callback and ordinary record attempt. -/
theorem expansion (qGenerate qSign qKem : Nat) (bounds : FreshBounds) (budget : Budget) :
    allowance qGenerate qSign qKem bounds budget = production budget := by
  simp [allowance, production, RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendHash.cost,
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendHash.recordCost,
    RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.budget,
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
    PqxdhDeploymentCompileSecrecy.wrapCost, Budget.cap, Fin.sum_univ_succ]
  omega

/-- The existing conservative public whole-prefix hash envelope dominates the actual initial-payload production bill without dropping unused original coordinates. -/
theorem le_envelope (qGenerate qSign qKem : Nat) (bounds : FreshBounds) (budget : Budget) :
    allowance qGenerate qSign qKem bounds budget ≤ envelope budget := by
  rw [expansion]
  simp only [production, envelope, Budget.sends, Budget.receives]
  omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashBudget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashBudget.expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashBudget.expansion

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashBudget.le_envelope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashBudget.le_envelope
