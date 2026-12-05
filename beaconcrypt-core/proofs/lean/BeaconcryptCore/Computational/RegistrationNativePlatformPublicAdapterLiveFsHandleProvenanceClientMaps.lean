-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceLowFacts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient
/-! Pure root-to-root maps retain complete client bookkeeping, including snapshot order, source kind/session, public roster, ledger, disclosure history and decision flag. They serve both handle erasure and exact tagged byte projection. -/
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

def mapInfoG {A B : Type} (f : A → B) (info : Info A) : Info B :=
  ⟨info.kind, f info.root, info.session⟩

def mapRootsG {A B : Type} (f : A → B) (roots : Roots A) : Roots B :=
  fun owner => (roots owner).map (mapInfoG f)

def mapSnapshotG {A B : Type} (f : A → B) (snapshot : Snapshot A) : Snapshot B :=
  ⟨snapshot.scope, snapshot.depth, snapshot.origin.map (mapInfoG f), snapshot.publicRoster⟩

def mapViewG {A B : Type} (f : A → B)
    (view : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View A) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View B :=
  ⟨view.parsed, view.depth, view.roster, fun token => (view.tokens token).map f⟩

def mapClientG {A B : Type} (f : A → B)
    (state : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG A source KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG B source KemSK :=
  ⟨state.ledger, mapRootsG f state.roots, state.snapshots.map (mapSnapshotG f), state.history, state.flag⟩

theorem mapViewG_realize {A : Type} (f : A → ratchet.RatchetChain)
    (view : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View A) :
    mapViewG f view = RegistrationNativePlatformPublicAdapterLiveFsHandleClient.mapView f view := rfl

theorem mapClientG_realize {A : Type} (f : A → ratchet.RatchetChain)
    (state : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG A source KemSK) :
    mapClientG f state = RegistrationNativePlatformPublicAdapterLiveFsHandleClient.projC f state := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.mapInfoG' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.mapInfoG
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.mapRootsG' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.mapRootsG
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.mapSnapshotG' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.mapSnapshotG
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.mapViewG' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.mapViewG
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.mapClientG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.mapClientG
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.mapViewG_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.mapViewG_realize
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.mapClientG_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.mapClientG_realize
