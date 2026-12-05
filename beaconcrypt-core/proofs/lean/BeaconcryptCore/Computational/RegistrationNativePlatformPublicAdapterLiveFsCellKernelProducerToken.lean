-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerWitness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerViewToken
/-! Read the actual Build opening token by handle and recover its exact private producer record. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerToken
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (Binding)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor (Entry)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory (Covered)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {World : Type}

/-- A present native token root is linked by its literal session index to the same recorded Binding and its symbolic root reference. -/
theorem token_entry (opening : RegistrationNativeKemServerState.State n source)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (render : World → RegistrationServerRootCompiler.Local n) (history : List Binding) (entries : List Entry)
    (positions : entries.map Entry.binding = history) (covered : Covered history store)
    (restored : opening.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore memo.roots render store)
    (handle : Nat) (root : ratchet.RatchetChain)
    (found : RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot opening handle = some root) :
    ∃ entry ∈ entries, entry.binding.handle = handle ∧ root.bytes = memo.roots entry.binding.root.key := by
  cases slot : store.sessions[handle]? with
  | none =>
    simp [RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot, restored,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, List.getElem?_map, slot] at found
  | some option => cases option with
    | none =>
      simp [RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot, restored,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, List.getElem?_map, slot] at found
    | some ready =>
      obtain ⟨binding, present, sameHandle, exactReady⟩ := covered handle ready slot
      have rootEq : root.bytes = memo.roots binding.root.key := by
        simp only [RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot, restored,
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, List.getElem?_map, slot,
          Option.map_some, Option.join_some] at found
        rw [exactReady] at found
        cases found
        rfl
      rw [← positions, List.mem_map] at present
      obtain ⟨entry, member, same⟩ := present
      exact ⟨entry, member, by simpa [same] using sameHandle, by simpa [same] using rootEq⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerToken
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerToken.token_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerToken.token_entry
