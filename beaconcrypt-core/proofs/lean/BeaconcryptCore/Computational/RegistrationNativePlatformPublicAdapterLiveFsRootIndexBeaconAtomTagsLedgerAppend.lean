-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsLedgerSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsHistoryBase
/-! Public transcript appends preserve the exact successful-Finish receipts. A new success cannot replace an older terminal receipt for its local owner. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags
open RegistrationNativeSecretWordLifecycleOwnerPhase (NativeDone)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (Roots)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot (Snapshot)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT)
variable {source : RegistrationNativeMldsa.Source}
local notation "Owners" => RegistrationNativeBeaconFrontend.State source
local notation "Receipt" => Nat → Nat → Slice U8 → Option PqxdhCorrelatedExtractFamily.Message → Prop

def NonFinish : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain → Prop
  | .inl (.inr (.finish _ _)) => False
  | _ => True

theorem finish_lookup_nonfinish (transcript : List PqxdhDeploymentInterface.Entry)
    (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) (outside : NonFinish query)
    (reply : RegistrationNativeInterface.FullSpec.Range (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query)) (index : Nat) :
    PqxdhDeploymentTranscript.finishOf (transcript ++ [RegistrationNativeInterface.Entry.erase
      ⟨RegistrationNativePlatformPublicAdapterInterface.nativeQuery query, reply⟩]) index =
      PqxdhDeploymentTranscript.finishOf transcript index := by
  rw [finish_lookup_append]
  suffices absent : PqxdhDeploymentTranscript.finishOf [RegistrationNativeInterface.Entry.erase
      ⟨RegistrationNativePlatformPublicAdapterInterface.nativeQuery query, reply⟩] index = none by
    rw [absent]
    cases PqxdhDeploymentTranscript.finishOf transcript index <;> rfl
  rcases query with (coin | command) | secrecy
  · rfl
  · cases command
    all_goals first | rfl | exact False.elim outside
  · cases secrecy <;> rfl

theorem finish_lookup_foreign (transcript : List PqxdhDeploymentInterface.Entry) (index target : Nat) (raw application : Pqxdh.Bytes)
    (different : target ≠ index) :
    PqxdhDeploymentTranscript.finishOf (transcript ++ [⟨.inl (.inr (.finish target raw)), some application⟩]) index =
      PqxdhDeploymentTranscript.finishOf transcript index := by
  have absent : PqxdhDeploymentTranscript.finishOf [⟨.inl (.inr (.finish target raw)), some application⟩] index = none := by
    simp [PqxdhDeploymentTranscript.finishOf, different]
  rw [finish_lookup_append, absent]
  cases PqxdhDeploymentTranscript.finishOf transcript index <;> rfl

theorem stored_birth_append_finish (receipt : Receipt) (before after : Owners) (transcript : List PqxdhDeploymentInterface.Entry)
    (target : Nat) (raw application : Pqxdh.Bytes) (prefixProof : HandlePrefix before after)
    (done : ∀ index, NativeDone index before → NativeDone index after) (unavailable : NativeDone target before → False)
    (index : Nat) (tag : Option PqxdhCorrelatedExtractFamily.Message) (prior : StoredBirth receipt before transcript index tag) :
    StoredBirth receipt after (transcript ++ [⟨.inl (.inr (.finish target raw)), some application⟩]) index tag := by
  obtain ⟨handle, oldRaw, born, found, consumed, agreed⟩ := prior
  have different : target ≠ index := by
    intro same
    cases same
    exact unavailable consumed
  refine ⟨handle, oldRaw, born, handle_at_frame before after prefixProof index handle found, done index consumed, ?_⟩
  intro published recorded
  rw [finish_lookup_foreign transcript index target raw application different] at recorded
  exact agreed published recorded

theorem roots_append_finish (receipt : Receipt) (before after : Owners) (transcript : List PqxdhDeploymentInterface.Entry)
    (target : Nat) (raw application : Pqxdh.Bytes) (prefixProof : HandlePrefix before after)
    (done : ∀ index, NativeDone index before → NativeDone index after) (unavailable : NativeDone target before → False)
    (roots : Roots RootT) (prior : RootBirths receipt before transcript roots) :
    RootBirths receipt after (transcript ++ [⟨.inl (.inr (.finish target raw)), some application⟩]) roots := by
  intro owner info found
  exact ⟨(prior owner info found).1, fun index identified => stored_birth_append_finish receipt before after transcript
    target raw application prefixProof done unavailable index info.root.2 ((prior owner info found).2 index identified)⟩

theorem snapshots_append_finish (receipt : Receipt) (before after : Owners) (transcript : List PqxdhDeploymentInterface.Entry)
    (target : Nat) (raw application : Pqxdh.Bytes)
    (done : ∀ index, NativeDone index before → NativeDone index after) (unavailable : NativeDone target before → False)
    (snapshots : List (Snapshot RootT)) (prior : SnapshotBirths receipt before transcript snapshots) :
    SnapshotBirths receipt after (transcript ++ [⟨.inl (.inr (.finish target raw)), some application⟩]) snapshots := by
  intro snapshot member info origin beacon
  obtain ⟨index, handle, oldRaw, scope, born, found, consumed, agreed⟩ := prior snapshot member info origin beacon
  have different : target ≠ index := by
    intro same
    cases same
    exact unavailable consumed
  refine ⟨index, handle, oldRaw, scope, born, found, done index consumed, ?_⟩
  intro published recorded
  rw [finish_lookup_foreign transcript index target raw application different] at recorded
  exact agreed published recorded

theorem history_append_finish (before after : Owners) (transcript : List PqxdhDeploymentInterface.Entry)
    (target : Nat) (raw application : Pqxdh.Bytes)
    (done : ∀ index, NativeDone index before → NativeDone index after) (consumed : NativeDone target after)
    (prior : HistoryDone before transcript) :
    HistoryDone after (transcript ++ [⟨.inl (.inr (.finish target raw)), some application⟩]) := by
  intro index published recorded
  by_cases same : target = index
  · subst index
    exact consumed
  · rw [finish_lookup_foreign transcript index target raw application same] at recorded
    exact done index (prior index published recorded)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.NonFinish' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.NonFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_lookup_nonfinish' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_lookup_nonfinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_lookup_foreign' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_lookup_foreign

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.stored_birth_append_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.stored_birth_append_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.roots_append_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.roots_append_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.snapshots_append_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.snapshots_append_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.history_append_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.history_append_finish
