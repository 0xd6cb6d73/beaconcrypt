-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsWorkBill
/-! Ledger identities for the later-disclosure endpoint. The hash component of the actual archival World bill, at every target, is written out in the dc5 public budget coordinates: one startup unit, then create, 4 per bundle, 4 per accept, 20 per build, 4 per finish, 2 per direct hash, one per send and one per receive, plus the adaptive post hash cap. These are the coefficients of `RegistrationNativePlatformPublicBoundLedger.validationHashes_expansion`, whose sum at equal aggregate caps `q` is `37q+1` (`RegistrationNativePlatformPublicBoundLedger.equal_hashes`); that module is not imported here. The endpoint ranges over exactly `accept * (create + 1)` targets. These are resource identities, not new security bounds, and they add no premise. -/
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureLedger
open PqxdhDeploymentInterface (Budget FreshBounds)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)

/-- The hash component of the actual archival World bill, expanded in the dc5 public budget coordinates, is the same at every target: `1 + C + 4U + 4A + 20B + 4F + 2D + S + R` plus the post hash cap. -/
theorem hash_bill_expansion (budget : Budget) (bounds : FreshBounds)
    (qGenerate qKeygen qPacket qRegistration qEncap qPeer qSign qBytes : Nat)
    (postCaps : Fin 3 → Nat) (target : Target budget) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bill budget bounds qGenerate qKeygen
        qPacket qRegistration qEncap qPeer qSign qBytes postCaps target .hash =
      1 + budget.create + 4 * budget.bundle + 4 * budget.accept + 20 * budget.build +
        4 * budget.finish + 2 * budget.hash + budget.sends + budget.receives + postCaps 2 := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureBills.hash_bill]
  rfl

/-- The public target count is `accept * (create + 1)`. -/
theorem targets_eq (budget : Budget) :
    budget.targets = budget.accept * (budget.create + 1) := rfl

/-- The later-disclosure endpoint has exactly `accept * (create + 1)` targets. -/
theorem targets_card (budget : Budget) :
    Fintype.card (Target budget) = budget.accept * (budget.create + 1) :=
  (RegistrationNativePlatformPublicAdapterTargetCoordinates.target_card budget).trans (targets_eq budget)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureLedger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureLedger.hash_bill_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureLedger.hash_bill_expansion

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureLedger.targets_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureLedger.targets_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureLedger.targets_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureLedger.targets_card
