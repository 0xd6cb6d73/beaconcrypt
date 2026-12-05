-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessAgreement
/-! The same-run provenance projection and Handle erasure retain identical client fields. Mapping roots preserves the source owner-kind facts; the byte and Handle event inputs are obtained from the same complete state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG projC)
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
  (mapClientG mapRootsG mapInfoG mapSnapshotG ClientKinds RootO realizeRootO)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

/-- Complete client mapping composes without changing ledger, history, flag or snapshot order. -/
theorem client_map_comp {A B C : Type} (f : B → C) (g : A → B) (state : StateG A source KemSK) :
    mapClientG f (mapClientG g state) = mapClientG (fun root => f (g root)) state := by
  unfold mapClientG mapRootsG
  congr 1
  · funext owner
    change ((state.roots owner).map (mapInfoG g)).map (mapInfoG f) =
      (state.roots owner).map (mapInfoG (fun root => f (g root)))
    cases state.roots owner <;> rfl
  · rw [List.map_map]
    apply List.map_congr_left
    intro snapshot _
    dsimp only [Function.comp_def, mapSnapshotG, mapInfoG]
    cases snapshot.origin <;> rfl

/-- Root mapping preserves every original current and snapshot owner-kind fact. -/
theorem client_kinds_map {A B : Type} (f : A → B) (state : StateG A source KemSK)
    (prior : ClientKinds state) : ClientKinds (mapClientG f state) := by
  constructor
  · intro owner info found
    change (state.roots owner).map (mapInfoG f) = some info at found
    obtain ⟨original, retained, rfl⟩ := Option.map_eq_some_iff.mp found
    exact prior.roots owner original retained
  · intro snapshot inside info found
    change snapshot ∈ state.snapshots.map (mapSnapshotG f) at inside
    obtain ⟨original, retained, rfl⟩ := List.mem_map.mp inside
    change original.origin.map (mapInfoG f) = some info at found
    obtain ⟨originalInfo, origin, rfl⟩ := Option.map_eq_some_iff.mp found
    exact prior.snapshots original retained originalInfo origin

/-- The original tagged byte client projection is the realization of the same complete erased Handle client. -/
theorem projected_client (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (state : StateG RootO source KemSK) :
    projC Prod.fst (mapClientG (realizeRootO crypto root) state) =
      projC (CellService.realize crypto (CellService.ofRoot crypto root)) (mapClientG Prod.fst state) := by
  rw [← RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.mapClientG_realize,
    ← RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.mapClientG_realize,
    client_map_comp, client_map_comp]
  rfl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.client_map_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.client_map_comp
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.client_kinds_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.client_kinds_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.projected_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.projected_client
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
