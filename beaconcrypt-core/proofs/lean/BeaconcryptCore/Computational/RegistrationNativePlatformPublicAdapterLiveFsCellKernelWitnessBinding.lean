-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory
/-! Retain the exact Server Binding when a one-use token becomes a live Server peer. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessBinding
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (Binding)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (Info Roots update)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory (Covered)
variable {World : Type}

/-- Every symbolic Server origin carries its actual retained Binding and exact consumed handle. -/
def ServerCovered (history : List Binding) (roots : Roots Key) : Prop :=
  ∀ owner info, roots owner = some info → info.kind = .server →
    ∃ binding ∈ history, info.session = some binding.handle ∧ info.root = binding.root.key

/-- A live one-use reference identifies the exact Binding at its actual handle. -/
theorem token_covered (history : List Binding)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (covered : Covered history store) (handle : Nat) (root : Key)
    (found : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference store handle = some root) :
    ∃ binding ∈ history, binding.handle = handle ∧ binding.root.key = root := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference at found
  cases slot : store.sessions[handle]? with
  | none => simp [slot] at found
  | some entry => cases entry with
    | none => simp [slot] at found
    | some ready =>
      simp only [slot, Option.join_some, Option.map_some, Option.some.injEq] at found
      obtain ⟨binding, present, sameHandle, sameReady⟩ := covered handle ready slot
      refine ⟨binding, present, sameHandle, ?_⟩
      subst ready
      simpa [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer] using found

/-- Actual Build and Finish update the symbolic origin table without losing Server Binding provenance. -/
theorem update_covered (history : List Binding)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (roots : Roots Key) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (obs : List (Option Key))
    (prior : ServerCovered history roots) (covered : Covered history store) :
    ServerCovered history (update query reply obs (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference store) roots) := by
  classical
  rcases query with ((coin | command) | refused)
  · exact prior
  · cases command with
    | build handle application =>
      cases reply with
      | none => exact prior
      | some response =>
        intro owner info found server
        by_cases same : owner = .serverPeer response.keyId
        · subst owner
          simp only [update, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build,
            Function.update_self] at found
          cases token : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference store handle with
          | none => simp [token] at found
          | some root =>
            simp only [token, Option.map_some, Option.some.injEq] at found
            subst info
            obtain ⟨binding, present, sameHandle, sameRoot⟩ := token_covered history store covered handle root token
            exact ⟨binding, present, congrArg some sameHandle.symm, sameRoot.symm⟩
        · have old : roots owner = some info := by
            simpa [update, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build, same] using found
          exact prior owner info old server
    | finish index packet =>
      cases reply with
      | none => exact prior
      | some response =>
        intro owner info found server
        by_cases same : owner = .beacon index
        · subst owner
          simp only [update, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.finish,
            Function.update_self] at found
          cases selected : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last obs with
          | none => simp [selected] at found
          | some root =>
            simp only [selected, Option.map_some, Option.some.injEq] at found
            subst info
            cases server
        · have old : roots owner = some info := by
            simpa [update, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.finish, same] using found
          exact prior owner info old server
    | _ => exact prior
  · exact prior

/-- Every captured Server-origin snapshot keeps the exact source Binding for its consumed handle. -/
def SnapshotsCovered (history : List Binding)
    (snapshots : List (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.Snapshot Key)) : Prop :=
  ∀ snapshot ∈ snapshots, ∀ info, snapshot.origin = some info → info.kind = .server →
    ∃ binding ∈ history, info.session = some binding.handle ∧ info.root = binding.root.key

/-- Recording a test snapshot uses the old origin table, so it retains the same Binding. -/
theorem note_covered (history : List Binding) (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (depth : Option Nat)
    (entries : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.Roster)
    (roots : Roots Key) (snapshots : List (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.Snapshot Key))
    (prior : ServerCovered history roots) (captured : SnapshotsCovered history snapshots) :
    SnapshotsCovered history (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note scope query depth entries roots snapshots) := by
  cases scope with
  | none => exact captured
  | some selected =>
    by_cases send : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.isSend query
    · intro snapshot present info origin server
      simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note, send, ↓reduceIte] at present
      rcases List.mem_append.mp present with old | fresh
      · exact captured snapshot old info origin server
      · rcases List.mem_singleton.mp fresh with rfl
        exact prior _ info origin server
    · simpa [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note, send] using captured

/-- Both the live Server-origin table and captured snapshots preserve Binding provenance through an actual Low update. -/
theorem step_covered (history : List Binding)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (obs : List (Option Key))
    (depth : Option Nat) (entries : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.Roster)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep.State Key)
    (prior : ServerCovered history before.roots) (captured : SnapshotsCovered history before.snapshots)
    (covered : Covered history store) :
    let next := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep.step scope query reply obs
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference store) depth entries before
    ServerCovered history next.roots ∧ SnapshotsCovered history next.snapshots := by
  exact ⟨update_covered history store before.roots query reply obs prior covered,
    note_covered history scope query depth entries before.roots before.snapshots prior captured⟩

/-- Later receipt records preserve all already captured Server origins. -/
theorem grow (old new : List Binding) (roots : Roots Key)
    (snapshots : List (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.Snapshot Key))
    (prior : ServerCovered old roots) (captured : SnapshotsCovered old snapshots)
    (extension : ∀ binding, binding ∈ old → binding ∈ new) :
    ServerCovered new roots ∧ SnapshotsCovered new snapshots := by
  constructor
  · intro owner info found server
    obtain ⟨binding, present, session, root⟩ := prior owner info found server
    exact ⟨binding, extension binding present, session, root⟩
  · intro snapshot present info found server
    obtain ⟨binding, recorded, session, root⟩ := captured snapshot present info found server
    exact ⟨binding, extension binding recorded, session, root⟩

#guard_full_output_values update_covered includes [token_covered]
#guard_full_output_values step_covered includes [update_covered, note_covered]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessBinding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessBinding.ServerCovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessBinding.ServerCovered
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessBinding.token_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessBinding.token_covered
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessBinding.update_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessBinding.update_covered
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessBinding.SnapshotsCovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessBinding.SnapshotsCovered
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessBinding.note_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessBinding.note_covered
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessBinding.step_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessBinding.step_covered
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessBinding.grow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessBinding.grow
