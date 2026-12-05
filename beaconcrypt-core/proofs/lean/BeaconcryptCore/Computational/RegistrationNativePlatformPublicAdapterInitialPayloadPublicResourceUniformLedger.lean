-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxUniform
/-! The actual full initial-client source uniform allowance expands in the original public production coordinates. It includes nonselected cache misses, conservative seed allocations and individual primitive/reservation samplers. Initialization before the supplied client states remains separate. No cryptographic security-level claim follows from this resource identity. -/
open CoreModels Aeneas OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformLedger
open PqxdhDeploymentInterface (Budget FreshBounds)
open RegistrationNativePlatformPublicExternalCaps (Caps)

/-- Closed finite source bill for the literal whole adaptive initial client, including every failed callback. -/
theorem expansion (qGenerate qSign qKem : Nat) (caps : Caps) (bounds : FreshBounds) (budget : Budget) :
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxUniform.allowance qGenerate qSign qKem caps bounds budget =
      budget.coin + (qGenerate + qKem + 128) * budget.create + (4 * qSign + 96 + caps.packet) * budget.bundle +
        (qKem + 32 + caps.registration) * budget.accept +
        4 * (172 + 3 * qSign + 4 * caps.bytes + 3 * caps.packet + caps.peer) * budget.build +
        (12 * qKem + 236) * budget.finish + caps.bytes * (budget.serverSend + budget.beaconSend) := by
  simp [RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxUniform.allowance,
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendUniform.cost,
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform.leafCost,
    RegistrationNativePlatformPublicAdapterInitialPayloadNativeProfile.budget,
    RegistrationNativePlatformPublicNativeCaps.cost, RegistrationNativePlatformPublicExternalCaps.cost,
    RegistrationNativePrimitiveCosts.coinCost, RegistrationNativePublicationCosts.hashCost,
    RegistrationNativeCreateCosts.createBill, RegistrationNativeCreateCosts.prepareBill,
    RegistrationNativeCreateCosts.administrativeCost, RegistrationNativeBundleCosts.bundleBill,
    RegistrationNativeBundleCosts.outgoingCost, RegistrationNativePlatformPublicNativeAccept.acceptBill,
    PqxdhDeploymentCompileSecrecy.wrapCost, Budget.cap, Fin.sum_univ_succ]
  ring

/-- Unavailable ordinary test/fresh caps do not enter this exact initial-profile allowance; all production caps remain original. -/
theorem unavailable (qGenerate qSign qKem : Nat) (caps : Caps) (bounds : FreshBounds) (budget : Budget)
    (tests fresh : Nat) :
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxUniform.allowance qGenerate qSign qKem caps bounds
      { budget with test := tests, fresh := fresh } =
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxUniform.allowance qGenerate qSign qKem caps bounds budget := by
  rw [expansion, expansion]

/-- This source allowance is independent of the legacy fresh-byte limits because no ordinary fresh command exists in the initial profile. -/
theorem fresh_bounds (qGenerate qSign qKem : Nat) (caps : Caps) (first second : FreshBounds) (budget : Budget) :
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxUniform.allowance qGenerate qSign qKem caps first budget =
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCtxUniform.allowance qGenerate qSign qKem caps second budget := by
  rw [expansion, expansion]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformLedger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformLedger.expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformLedger.expansion

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformLedger.unavailable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformLedger.unavailable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformLedger.fresh_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformLedger.fresh_bounds
