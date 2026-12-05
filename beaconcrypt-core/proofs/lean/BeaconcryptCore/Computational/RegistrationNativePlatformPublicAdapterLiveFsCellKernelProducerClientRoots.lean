-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerToken
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore
/-! Tie the actual byte-valued client birth table and snapshots to exact private producer entries by their consumed session handles. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor (Entry)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (ClientRoots RootInfo)
open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore (ClientSnapshot)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory (Covered)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {World KemSK : Type}

/-- Each recorded Server peer identifies its exact producer by the consumed handle, not by root bytes. -/
def TableCovered (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (entries : List Entry) (roots : ClientRoots) : Prop :=
  ∀ owner info, roots owner = some info → info.kind = .server →
    ∃ entry ∈ entries, info.session = some entry.binding.handle ∧ info.root.bytes = memo.roots entry.binding.root.key

/-- Actual Build and Finish metadata updates preserve producer coverage at a fixed source memo. -/
theorem update_covered (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (entries : List Entry) (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (render : World → RegistrationServerRootCompiler.Local n) (opening : RegistrationNativeKemServerState.State n source)
    (roots : ClientRoots) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (obs : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs)
    (prior : TableCovered memo entries roots) (covered : Covered (entries.map Entry.binding) store)
    (restored : opening.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore memo.roots render store) :
    TableCovered memo entries (RegistrationNativePlatformPublicAdapterLiveFsServerView.clientUpdate query reply obs opening roots) := by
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
          simp only [RegistrationNativePlatformPublicAdapterLiveFsServerView.clientUpdate,
            RegistrationNativePlatformPublicAdapterLiveFsServerView.buildUpdate, Function.update_self] at found
          cases token : RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot opening handle with
          | none => simp [token] at found
          | some root =>
            simp only [token, Option.map_some, Option.some.injEq] at found
            subst info
            obtain ⟨entry, present, sameHandle, sameRoot⟩ := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerToken.token_entry
              opening memo store render (entries.map Entry.binding) entries rfl covered restored handle root token
            exact ⟨entry, present, congrArg some sameHandle.symm, sameRoot⟩
        · have old : roots owner = some info := by
            simpa [RegistrationNativePlatformPublicAdapterLiveFsServerView.clientUpdate,
              RegistrationNativePlatformPublicAdapterLiveFsServerView.buildUpdate, same] using found
          exact prior owner info old server
    | finish index packet =>
      cases reply with
      | none => exact prior
      | some response =>
        intro owner info found server
        by_cases same : owner = .beacon index
        · subst owner
          simp only [RegistrationNativePlatformPublicAdapterLiveFsServerView.clientUpdate,
            RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.finishUpdate, Function.update_self] at found
          cases selected : RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed obs with
          | none => simp [selected] at found
          | some root =>
            simp only [selected, Option.map_some, Option.some.injEq] at found
            subst info
            cases server
        · have old : roots owner = some info := by
            simpa [RegistrationNativePlatformPublicAdapterLiveFsServerView.clientUpdate,
              RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.finishUpdate, same] using found
          exact prior owner info old server
    | _ => exact prior
  · exact prior


/-- A captured Server snapshot retains the same exact producer entry and interpreted root. -/
def SnapshotsCovered (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (entries : List Entry) (snapshots : List (ClientSnapshot n source)) : Prop :=
  ∀ snapshot ∈ snapshots, ∀ info, snapshot.origin = some info → info.kind = .server →
    ∃ entry ∈ entries, info.session = some entry.binding.handle ∧ info.root.bytes = memo.roots entry.binding.root.key

/-- Capturing the actual opening snapshot copies the already covered root entry. -/
theorem note_covered (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (entries : List Entry) (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (opening : RegistrationNativeKemServerState.State n source)
    (before : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK)
    (prior : TableCovered memo entries before.roots) (captured : SnapshotsCovered memo entries before.snapshots) :
    SnapshotsCovered memo entries (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.note scope query opening before) := by
  cases scope with
  | none => exact captured
  | some selected =>
    by_cases send : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.isSend query
    · intro snapshot present info origin server
      simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.note, send, ↓reduceIte] at present
      rcases List.mem_append.mp present with old | fresh
      · exact captured snapshot old info origin server
      · rcases List.mem_singleton.mp fresh with rfl
        exact prior _ info origin server
    · simpa [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.note, send] using captured


/-- Existing origins remain covered as history grows and recorded reference values stay fixed. -/
theorem advance (memo next : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (entries later : List Entry) (roots : ClientRoots) (snapshots : List (ClientSnapshot n source))
    (prior : TableCovered memo entries roots) (captured : SnapshotsCovered memo entries snapshots)
    (extension : ∀ entry ∈ entries, entry ∈ later)
    (stable : ∀ entry ∈ entries, next.roots entry.binding.root.key = memo.roots entry.binding.root.key) :
    TableCovered next later roots ∧ SnapshotsCovered next later snapshots := by
  constructor
  · intro owner info found server
    obtain ⟨entry, present, handle, root⟩ := prior owner info found server
    exact ⟨entry, extension entry present, handle, root.trans (stable entry present).symm⟩
  · intro snapshot present info found server
    obtain ⟨entry, recorded, handle, root⟩ := captured snapshot present info found server
    exact ⟨entry, extension entry recorded, handle, root.trans (stable entry recorded).symm⟩

#guard_full_output_values update_covered includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerToken.token_entry]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots.TableCovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots.TableCovered
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots.update_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots.update_covered
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots.SnapshotsCovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots.SnapshotsCovered
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots.note_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots.note_covered
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots.advance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots.advance
