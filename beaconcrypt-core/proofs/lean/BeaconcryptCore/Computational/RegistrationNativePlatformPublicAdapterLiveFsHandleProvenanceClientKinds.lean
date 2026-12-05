-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceLastReceipt
/-! Actual Build/Finish updates retain the source owner kind, and capture-before-update snapshots retain the matching owner kind at their exact scope. These pure shape facts are derived from the literal client bookkeeping, without a caller kind or scope assumption. -/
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

open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (Kind)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (Info Roots)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (Low updateG finishG)

def ownerKind : RecordOwner → Kind
  | .serverPeer _ => .server
  | .beacon _ => .beacon

theorem update_kind {Root : Type} (query : Low.Domain) (reply : Low.Range query) (lastValue : Option Root)
    (tokens : Nat → Option Root) (roots : Roots Root)
    (prior : ∀ owner info, roots owner = some info → info.kind = ownerKind owner)
    (owner : RecordOwner) (info : Info Root)
    (found : updateG query reply lastValue tokens roots owner = some info) : info.kind = ownerKind owner := by
  rcases query with ((coin | command) | refused)
  · exact prior owner info found
  · cases command <;> try exact prior owner info found
    · rename_i token payload
      cases reply with
      | none => exact prior owner info found
      | some response =>
          by_cases same : owner = .serverPeer response.keyId
          · subst owner
            simp only [updateG, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build,
              Function.update_self, Option.map_eq_some_iff] at found
            obtain ⟨value, _token, rfl⟩ := found
            rfl
          · apply prior owner info
            simpa only [updateG, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build,
              Function.update_of_ne same] using found
    · rename_i publicIndex raw
      cases reply with
      | none => exact prior owner info found
      | some response =>
          by_cases same : owner = .beacon publicIndex
          · subst owner
            simp only [updateG, finishG, Function.update_self, Option.map_eq_some_iff] at found
            obtain ⟨value, _last, rfl⟩ := found
            rfl
          · apply prior owner info
            simpa only [updateG, finishG, Function.update_of_ne same] using found
  · exact prior owner info found

open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope isSend)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot (Snapshot note)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic (Roster)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget (recordOwner)

theorem note_kind {Root : Type} (currentScope : Option Scope) (query : Low.Domain) (depth : Option Nat)
    (entries : Roster) (roots : Roots Root) (snapshots : List (Snapshot Root))
    (rootKinds : ∀ owner info, roots owner = some info → info.kind = ownerKind owner)
    (snapshotKinds : ∀ snapshot ∈ snapshots, ∀ info, snapshot.origin = some info →
      info.kind = ownerKind (recordOwner snapshot.scope.handle))
    (snapshot : Snapshot Root) (inside : snapshot ∈ note currentScope query depth entries roots snapshots)
    (info : Info Root) (found : snapshot.origin = some info) :
    info.kind = ownerKind (recordOwner snapshot.scope.handle) := by
  cases currentScope with
  | none => exact snapshotKinds snapshot inside info found
  | some selected =>
      by_cases send : isSend query
      · simp only [note, send, ite_true, List.mem_append, List.mem_singleton] at inside
        rcases inside with old | rfl
        · exact snapshotKinds snapshot old info found
        · exact rootKinds (recordOwner selected.handle) info found
      · apply snapshotKinds snapshot _ info found
        simpa [note, send] using inside

structure ClientKinds {Root : Type} (state : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG Root source KemSK) : Prop where
  roots : ∀ owner info, state.roots owner = some info → info.kind = ownerKind owner
  snapshots : ∀ snapshot ∈ state.snapshots, ∀ info, snapshot.origin = some info →
    info.kind = ownerKind (recordOwner snapshot.scope.handle)

theorem afterLow_kinds {Root ObsT : Type} (lastValue : ObsT → Option Root) (currentScope : Option Scope)
    (query : Low.Domain) (reply : Low.Range query) (obs : ObsT)
    (view : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View Root)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG Root source KemSK)
    (prior : ClientKinds before) :
    ClientKinds (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG lastValue currentScope query reply obs view before) :=
  ⟨update_kind query reply (lastValue obs) view.tokens before.roots prior.roots,
    note_kind currentScope query (currentScope.bind view.depth) view.roster before.roots before.snapshots
      prior.roots prior.snapshots⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ownerKind' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ownerKind
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.update_kind' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.update_kind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.note_kind' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.note_kind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ClientKinds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ClientKinds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.afterLow_kinds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.afterLow_kinds
