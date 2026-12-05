-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessBinding
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerStartup
/-! Link a Server origin to the exact private producer entry, without comparing secret byte values. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerWitness
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (Binding)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor (Entry)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (Roots)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessBinding (ServerCovered SnapshotsCovered)

/-- The entry at an actual receipt index contains exactly that receipt's complete Binding. -/
theorem entry_at (entries : List Entry) (history : List Binding) (index : Nat) (binding : Binding)
    (positions : entries.map Entry.binding = history) (found : history[index]? = some binding) :
    ∃ entry, entries[index]? = some entry ∧ entry.binding = binding := by
  have mapped := congrArg (fun list : List Binding => list[index]?) positions
  rw [List.getElem?_map, found] at mapped
  cases present : entries[index]? with
  | none => simp [present] at mapped
  | some entry =>
    refine ⟨entry, rfl, ?_⟩
    simpa [present] using mapped

/-- A concrete Server origin points to a complete stamped producer Binding with its exact consumed handle. -/
theorem server_origin (entries : List Entry) (history : List Binding) (roots : Roots Key)
    (positions : entries.map Entry.binding = history) (covered : ServerCovered history roots)
    (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner) (info : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Info Key)
    (found : roots owner = some info) (server : info.kind = .server) :
    ∃ entry ∈ entries, info.session = some entry.binding.handle ∧ info.root = entry.binding.root.key := by
  obtain ⟨binding, present, handle, root⟩ := covered owner info found server
  rw [← positions, List.mem_map] at present
  obtain ⟨entry, member, same⟩ := present
  exact ⟨entry, member, by simpa [same] using handle, by simpa [same] using root⟩

/-- A captured Server snapshot points to that same full producer record, even after its token was consumed. -/
theorem server_snapshot (entries : List Entry) (history : List Binding)
    (snapshots : List (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.Snapshot Key))
    (positions : entries.map Entry.binding = history) (covered : SnapshotsCovered history snapshots)
    (snapshot : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.Snapshot Key)
    (present : snapshot ∈ snapshots) (info : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Info Key)
    (found : snapshot.origin = some info) (server : info.kind = .server) :
    ∃ entry ∈ entries, info.session = some entry.binding.handle ∧ info.root = entry.binding.root.key := by
  obtain ⟨binding, member, handle, root⟩ := covered snapshot present info found server
  rw [← positions, List.mem_map] at member
  obtain ⟨entry, recorded, same⟩ := member
  exact ⟨entry, recorded, by simpa [same] using handle, by simpa [same] using root⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerWitness
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerWitness.entry_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerWitness.entry_at
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerWitness.server_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerWitness.server_origin
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerWitness.server_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerWitness.server_snapshot
