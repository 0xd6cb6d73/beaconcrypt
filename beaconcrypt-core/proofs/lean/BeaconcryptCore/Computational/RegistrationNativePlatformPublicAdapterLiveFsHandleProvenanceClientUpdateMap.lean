-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceClientMaps
/-! Generic root maps commute with the actual Build/Finish bookkeeping and pre-update snapshot capture. The proof changes only root values and retains each original callback, owner, kind, session and snapshot position. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (Info Roots)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot (Snapshot)

open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (Low updateG finishG)

theorem update_mapG {A B : Type} (f : A → B) (query : Low.Domain) (reply : Low.Range query)
    (lastValue : Option A) (tokens : Nat → Option A) (roots : Roots A) :
    updateG query reply (lastValue.map f) (fun token => (tokens token).map f) (mapRootsG f roots) =
      mapRootsG f (updateG query reply lastValue tokens roots) := by
  rcases query with ((coin | command) | refused)
  · rfl
  · cases command <;> try rfl
    · rename_i token request
      cases reply with
      | none => rfl
      | some response =>
          funext owner
          by_cases same : owner = .serverPeer response.keyId <;>
            simp [updateG, mapRootsG, mapInfoG, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build,
              same, Option.map_map, Function.comp_def]
    · rename_i index request
      cases reply with
      | none => rfl
      | some response =>
          funext owner
          by_cases same : owner = .beacon index <;>
            simp [updateG, finishG, mapRootsG, mapInfoG, same, Option.map_map, Function.comp_def]
  · rfl

open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope isSend)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic (Roster)

theorem note_mapG {A B : Type} (f : A → B) (currentScope : Option Scope) (query : Low.Domain)
    (depth : Option Nat) (entries : Roster) (roots : Roots A) (snapshots : List (Snapshot A)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note currentScope query depth entries
      (mapRootsG f roots) (snapshots.map (mapSnapshotG f)) =
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note currentScope query depth entries
        roots snapshots).map (mapSnapshotG f) := by
  cases currentScope with
  | none => rfl
  | some selected =>
      by_cases send : isSend query
      · simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note, send, mapRootsG, mapSnapshotG]
      · simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note, send]

theorem after_mapG {A B ObsA ObsB : Type} (f : A → B) (g : ObsA → ObsB)
    (lastA : ObsA → Option A) (lastB : ObsB → Option B)
    (compat : ∀ obs, lastB (g obs) = (lastA obs).map f)
    (currentScope : Option Scope) (query : Low.Domain) (reply : Low.Range query) (obs : ObsA)
    (view : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View A)
    (state : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG A source KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG lastB currentScope query reply (g obs)
      (mapViewG f view) (mapClientG f state) =
      mapClientG f (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG lastA currentScope query reply obs view state) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG, mapClientG, mapViewG,
    compat, update_mapG, note_mapG]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.update_mapG' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.update_mapG

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.note_mapG' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.note_mapG

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.after_mapG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.after_mapG
