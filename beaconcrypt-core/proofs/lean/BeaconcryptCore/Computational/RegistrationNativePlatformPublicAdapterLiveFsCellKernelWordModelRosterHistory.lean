-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildConsume
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReceiptHistory
/-! Persistent source-coordinate provenance for each still-live reference token. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (Binding)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (State)
variable {n : Nat} {World : Type}

/-- Each live handle points to the exact Binding whose actual retain appended its token. -/
def Covered (history : List Binding) (store : State World) : Prop :=
  ∀ handle ready, store.sessions[handle]? = some (some ready) →
    ∃ binding ∈ history, binding.handle = handle ∧
      ready = RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding

/-- Extending private history and keeping the exact roster preserves every handle association. -/
theorem keep (old new : List Binding) (before : State World)
    (after : State (RegistrationServerRootCompiler.Local n))
    (prior : Covered old before) (history : ∀ binding, binding ∈ old → binding ∈ new)
    (same : after.sessions = before.sessions) : Covered new after := by
  intro handle ready found
  obtain ⟨binding, present, handleEq, readyEq⟩ := prior handle ready (by simpa only [same] using found)
  exact ⟨binding, history binding present, handleEq, readyEq⟩

/-- An actual append associates the freshly assigned index with that same Binding, while preserving older associations. -/
theorem append (history : List Binding) (before : State World)
    (after : State (RegistrationServerRootCompiler.Local n)) (binding : Binding)
    (prior : Covered history before)
    (handle : binding.handle = before.sessions.length)
    (sessions : after.sessions = before.sessions ++ [some (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding)]) :
    Covered (history ++ [binding]) after := by
  intro index ready found
  rw [sessions] at found
  by_cases old : index < before.sessions.length
  · rw [List.getElem?_append_left old] at found
    obtain ⟨earlier, present, indexEq, readyEq⟩ := prior index ready found
    exact ⟨earlier, List.mem_append_left _ present, indexEq, readyEq⟩
  · have bound := (List.getElem?_eq_some_iff.mp found).1
    simp only [List.length_append, List.length_cons, List.length_nil] at bound
    have equal : index = before.sessions.length := by omega
    subst index
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at found
    subst ready
    exact ⟨binding, List.mem_append_right _ (List.mem_singleton_self _), handle, rfl⟩

/-- A one-use take clears at most its own handle and leaves all surviving associations unchanged. -/
theorem take (history : List Binding) (before : State World)
    (after : State (RegistrationServerRootCompiler.Local n)) (handle : Nat)
    (prior : Covered history before)
    (sessions : after.sessions = (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).2.sessions) :
    Covered history after := by
  intro index ready found
  rw [sessions] at found
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take at found
  split at found
  · exact prior index ready found
  · exact prior index ready found
  · rename_i original originalFound
    by_cases same : index = handle
    · subst index
      simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp originalFound).1] at found
    · apply prior index ready
      simpa [List.getElem?_set, same] using found

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.Covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.Covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.take' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.take
