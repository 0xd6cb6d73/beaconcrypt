-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsHandleBase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsTerminal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient
/-! Pure historical receipt invariants for Beacon roots and snapshots retain local owner positions and the exact public first-success Finish input through callbacks and later public appends. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags
open RegistrationNativeSecretWordLifecycleOwnerPhase (NativeDone)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget (recordOwner)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope isSend)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot (Snapshot note)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic (roster)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (Roots Info)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT)
variable {source : RegistrationNativeMldsa.Source}
local notation "Owners" => RegistrationNativeBeaconFrontend.State source
local notation "Receipt" => Nat → Nat → Slice U8 → Option PqxdhCorrelatedExtractFamily.Message → Prop

def owner_kind : RecordOwner → RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.Kind
  | .serverPeer _ => .server
  | .beacon _ => .beacon

def HandleAt (owners : Owners) (index handle : Nat) : Prop :=
  (owners.map RegistrationNativeBeaconFrontend.Owner.kemHandle)[index]? = some handle

def StoredBirth (receipt : Receipt) (owners : Owners) (transcript : List PqxdhDeploymentInterface.Entry)
    (index : Nat) (tag : Option PqxdhCorrelatedExtractFamily.Message) : Prop :=
  ∃ handle raw, receipt index handle raw tag ∧ HandleAt owners index handle ∧ NativeDone index owners ∧
    ∀ published, PqxdhDeploymentTranscript.finishOf transcript index = some published → published = TranscriptAuthParts.absSlice raw

def RootBirths (receipt : Receipt) (owners : Owners) (transcript : List PqxdhDeploymentInterface.Entry) (roots : Roots RootT) : Prop :=
  ∀ owner info, roots owner = some info → info.kind = owner_kind owner ∧
    ∀ index, owner = .beacon index → StoredBirth receipt owners transcript index info.root.2

def SnapshotBirths (receipt : Receipt) (owners : Owners) (transcript : List PqxdhDeploymentInterface.Entry)
    (snapshots : List (Snapshot RootT)) : Prop :=
  ∀ snapshot ∈ snapshots, ∀ info, snapshot.origin = some info → info.kind = .beacon →
    ∃ index handle raw, snapshot.scope.handle = .owner index ∧ receipt index handle raw info.root.2 ∧
      snapshot.publicRoster.handles[index]? = some handle ∧ NativeDone index owners ∧
      ∀ published, PqxdhDeploymentTranscript.finishOf transcript index = some published → published = TranscriptAuthParts.absSlice raw

def HistoryDone (owners : Owners) (transcript : List PqxdhDeploymentInterface.Entry) : Prop :=
  ∀ index raw, PqxdhDeploymentTranscript.finishOf transcript index = some raw → NativeDone index owners

theorem handle_at_frame (before after : Owners) (prefixProof : HandlePrefix before after) (index handle : Nat)
    (found : HandleAt before index handle) : HandleAt after index handle := by
  obtain ⟨tail, same⟩ := prefixProof
  change (after.map RegistrationNativeBeaconFrontend.Owner.kemHandle)[index]? = some handle
  rw [← same, List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]
  exact found

theorem stored_birth_frame (receipt : Receipt) (before after : Owners) (transcript later : List PqxdhDeploymentInterface.Entry)
    (prefixProof : HandlePrefix before after) (done : ∀ index, NativeDone index before → NativeDone index after)
    (same : ∀ index, PqxdhDeploymentTranscript.finishOf later index = PqxdhDeploymentTranscript.finishOf transcript index)
    (index : Nat) (tag : Option PqxdhCorrelatedExtractFamily.Message) (prior : StoredBirth receipt before transcript index tag) :
    StoredBirth receipt after later index tag := by
  obtain ⟨handle, raw, born, found, consumed, agreed⟩ := prior
  exact ⟨handle, raw, born, handle_at_frame before after prefixProof index handle found, done index consumed,
    fun published recorded => agreed published (by rw [← same index]; exact recorded)⟩

theorem root_births_frame (receipt : Receipt) (before after : Owners) (transcript later : List PqxdhDeploymentInterface.Entry)
    (prefixProof : HandlePrefix before after) (done : ∀ index, NativeDone index before → NativeDone index after)
    (same : ∀ index, PqxdhDeploymentTranscript.finishOf later index = PqxdhDeploymentTranscript.finishOf transcript index)
    (roots : Roots RootT) (prior : RootBirths receipt before transcript roots) : RootBirths receipt after later roots := by
  intro owner info found
  exact ⟨(prior owner info found).1, fun index identified => stored_birth_frame receipt before after transcript later
    prefixProof done same index info.root.2 ((prior owner info found).2 index identified)⟩

theorem snapshot_births_frame (receipt : Receipt) (before after : Owners) (transcript later : List PqxdhDeploymentInterface.Entry)
    (done : ∀ index, NativeDone index before → NativeDone index after)
    (same : ∀ index, PqxdhDeploymentTranscript.finishOf later index = PqxdhDeploymentTranscript.finishOf transcript index)
    (snapshots : List (Snapshot RootT)) (prior : SnapshotBirths receipt before transcript snapshots) :
    SnapshotBirths receipt after later snapshots := by
  intro snapshot member info origin beacon
  obtain ⟨index, handle, raw, scope, born, found, consumed, agreed⟩ := prior snapshot member info origin beacon
  exact ⟨index, handle, raw, scope, born, found, done index consumed,
    fun published recorded => agreed published (by rw [← same index]; exact recorded)⟩

theorem capture_births (receipt : Receipt) (owners : Owners) (transcript : List PqxdhDeploymentInterface.Entry)
    (roots : Roots RootT) (snapshots : List (Snapshot RootT)) (scope : Option Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (depth : Option Nat)
    (prior : RootBirths receipt owners transcript roots) (saved : SnapshotBirths receipt owners transcript snapshots) :
    SnapshotBirths receipt owners transcript (note scope query depth (roster owners) roots snapshots) := by
  intro snapshot member info origin beacon
  cases scope with
  | none => exact saved snapshot member info origin beacon
  | some selected =>
    by_cases send : isSend query
    · simp only [note, send, ↓reduceIte, List.mem_append, List.mem_singleton] at member
      rcases member with old | rfl
      · exact saved snapshot old info origin beacon
      · have rooted := prior (recordOwner selected.handle) info origin
        cases found : selected.handle with
        | peer key =>
          have server : info.kind = .server := by simpa only [found, recordOwner, owner_kind] using rooted.1
          cases server.symm.trans beacon
        | owner index =>
          obtain ⟨handle, raw, born, atHandle, consumed, agreed⟩ := rooted.2 index (by simp only [found, recordOwner])
          exact ⟨index, handle, raw, rfl, born, atHandle, consumed, agreed⟩
    · exact saved snapshot (by simpa only [note, send, Bool.false_eq_true, ↓reduceIte] using member) info origin beacon
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.owner_kind' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.owner_kind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.HandleAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.HandleAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.StoredBirth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.StoredBirth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.RootBirths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.RootBirths

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.SnapshotBirths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.SnapshotBirths

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.HistoryDone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.HistoryDone

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.handle_at_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.handle_at_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.stored_birth_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.stored_birth_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.root_births_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.root_births_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.snapshot_births_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.snapshot_births_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.capture_births' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.capture_births
