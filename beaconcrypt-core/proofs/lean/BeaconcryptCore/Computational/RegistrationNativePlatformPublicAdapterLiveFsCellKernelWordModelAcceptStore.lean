-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient
/-! Reconstruct the pre-retain symbolic store from the actual framed native Server state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptStore
variable {n : Nat} {World : Type}

/-- Framed native sessions and stable private roots uniquely preserve the old token roster while actual public fields and World may change. -/
theorem leaf_store
    (beforeMemo afterMemo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (render : World → RegistrationServerRootCompiler.Local n)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (before leaf : RegistrationServerFrontendCompiler.State n)
    (initial : before = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore beforeMemo.roots render store)
    (referenced : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced beforeMemo store)
    (kept : ∀ key, key ∈ beforeMemo.used → key ∈ afterMemo.used ∧ afterMemo.roots key = beforeMemo.roots key)
    (sessions : leaf.sessions = before.sessions) :
    ∃ current : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (RegistrationServerRootCompiler.Local n),
      current.sessions = store.sessions ∧
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced afterMemo current ∧
      leaf = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore afterMemo.roots id current := by
  let current : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (RegistrationServerRootCompiler.Local n) :=
    ⟨leaf.control, leaf.pin, leaf.consumed, store.sessions, leaf.world⟩
  refine ⟨current, rfl, ?_, ?_⟩
  · intro ready present
    exact (kept ready.reference (referenced ready present)).1
  · have stable := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.restore beforeMemo afterMemo render store referenced
      (fun key recorded => (kept key recorded).2)
    have beforeAfter : before = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore afterMemo.roots render store := initial.trans stable.symm
    have same : leaf.sessions = store.sessions.map (Option.map (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token afterMemo.roots)) := by
      rw [sessions, beforeAfter]
      rfl
    cases leaf
    dsimp only at same
    simp only [current, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, id_eq]
    exact congrArg (fun roster => RegistrationServerFrontendCompiler.State.mk _ _ _ roster _) same

#guard_full_output_values leaf_store includes [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.restore]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptStore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptStore.leaf_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptStore.leaf_store
