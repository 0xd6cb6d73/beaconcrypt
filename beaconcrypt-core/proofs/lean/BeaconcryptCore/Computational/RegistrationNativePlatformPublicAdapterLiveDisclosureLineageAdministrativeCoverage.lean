-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage
/-! Exact administrative slot inheritance preserves arbitrary actual-root coverage predicates. The predicate may refer to the same chronological source tape; no fallback root or supplied origin assignment is introduced. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAdministrativeCoverage
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld (Inherited)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage (CoveredWorld)
variable {n : Nat}

theorem inherited_refl (origin : PqxdhRecordLiftWorld.State n) : Inherited origin origin :=
  ⟨rfl, fun _ _ _ found => found⟩

theorem inherited_trans (origin middle current : PqxdhRecordLiftWorld.State n)
    (first : Inherited origin middle) (second : Inherited middle current) : Inherited origin current :=
  ⟨second.1.trans first.1, fun owner shell kernel found => first.2 owner shell kernel (second.2 owner shell kernel found)⟩

theorem covered (serverAllowed : U64 → Prop) (beaconAllowed : Nat → Prop)
    (origin current : PqxdhRecordLiftWorld.State n) (inherited : Inherited origin current)
    (before : CoveredWorld serverAllowed beaconAllowed origin) : CoveredWorld serverAllowed beaconAllowed current := by
  constructor
  · intro server found
    rw [inherited.1] at found
    exact before.1 server found
  · intro owner shell kernel found
    exact before.2 owner shell kernel (inherited.2 owner shell kernel found)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAdministrativeCoverage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAdministrativeCoverage.inherited_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAdministrativeCoverage.inherited_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAdministrativeCoverage.inherited_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAdministrativeCoverage.inherited_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAdministrativeCoverage.covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAdministrativeCoverage.covered
