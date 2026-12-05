-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceBirthProgress

/-! The actual non-root birth cannot create a lineage sender. The fixed cell evaluator retains support of the same full original birth result, so its root and role facts follow internally rather than from a caller origin promise. This local layer retains all original optional and RustM branches; physical storage and the global selected-seal count remain downstream obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)

private theorem evaluated_service_full_support {A : Type}
    (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp ServiceSpec A) (result : A)
    (supported : result ∈ support (simulateQ (evaluateCells crypto world stop direction ordinal) work)) :
    result ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure value => simpa only [simulateQ_pure, support_pure, Set.mem_singleton_iff] using supported
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at supported
    obtain ⟨reply, _, continued⟩ := supported
    rw [mem_support_bind_iff]
    exact ⟨reply, by simp, ih reply continued⟩

/-- Every successful known-handle birth stores known handles in BOTH actual kernel chains. -/
theorem birth_known_kernel_chains (crypto : FixedHkdfSha512NoSaltSource) (beacon : Bool)
    (chain : RatchetChain) (kernel : Kernel) (material : Slot)
    (supported : some (RustM.ok kernel, material) ∈ support
      (simulateQ cellQueries (prepareBirth crypto beacon (.known chain)))) :
    (∃ value, kernel.send_chain.2 = .known value) ∧
    (∃ value, kernel.receive_chain.2 = .known value) := by
  simp only [prepareBirth, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH,
    step, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, bind_assoc, pure_bind] at supported
  rw [mem_support_bind_iff] at supported
  obtain ⟨actual, _, supported⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at supported
  have born := (congrArg Prod.fst (Option.some.inj supported)).symm
  have fields := post_birth_kernel_fields beacon _ _ kernel born
  rw [fields.1, fields.2.1]
  cases beacon <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- An actual successful birth can store a lineage sender only when its original handle is the root. -/
theorem birth_lineage_sender_root (crypto : FixedHkdfSha512NoSaltSource) (beacon : Bool)
    (rootHandle : CellService.Handle) (kernel : Kernel) (material : Slot) (index : Nat)
    (supported : some (RustM.ok kernel, material) ∈ support
      (simulateQ cellQueries (prepareBirth crypto beacon rootHandle)))
    (sender : kernel.send_chain.2 = .lineage index) : rootHandle = .root := by
  cases rootHandle with
  | root => rfl
  | lineage direction ordinal =>
    rw [birth_lineage_run] at supported
    simp only [support_pure, Set.mem_singleton_iff] at supported
    cases supported
  | known chain =>
    obtain ⟨value, known⟩ := (birth_known_kernel_chains crypto beacon chain kernel material supported).1
    rw [sender] at known
    cases known

/-- The actual fixed evaluator retains support of the SAME complete optional RustM-kernel/material birth result. -/
theorem evaluated_birth_full_support (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (beacon : Bool)
    (rootHandle : CellService.Handle) (result : Option (RustM Kernel × Slot))
    (supported : result ∈ support (simulateQ (evaluateCells crypto world stop direction ordinal)
      (simulateQ cellQueries (prepareBirth crypto beacon rootHandle)))) :
    result ∈ support (simulateQ cellQueries (prepareBirth crypto beacon rootHandle)) :=
  evaluated_service_full_support crypto world stop direction ordinal _ result supported

/-- Hidden material in the actual evaluated birth still originates at its SAME original root handle. -/
theorem evaluated_birth_hidden_root (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (beacon : Bool)
    (rootHandle : CellService.Handle) (born : RustM Kernel) (nonce : CtxNonce)
    (supported : some (born, Slot.hidden nonce) ∈ support (simulateQ (evaluateCells crypto world stop direction ordinal)
      (simulateQ cellQueries (prepareBirth crypto beacon rootHandle)))) : rootHandle = .root :=
  birth_hidden_root crypto beacon rootHandle born nonce
    (evaluated_birth_full_support crypto world stop direction ordinal beacon rootHandle _ supported)

/-- A lineage sender in the SAME actual evaluated birth implies its entering handle is the root. -/
theorem evaluated_birth_lineage_sender_root (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (beacon : Bool)
    (rootHandle : CellService.Handle) (kernel : Kernel) (material : Slot) (index : Nat)
    (supported : some (RustM.ok kernel, material) ∈ support (simulateQ (evaluateCells crypto world stop direction ordinal)
      (simulateQ cellQueries (prepareBirth crypto beacon rootHandle))))
    (sender : kernel.send_chain.2 = .lineage index) : rootHandle = .root :=
  birth_lineage_sender_root crypto beacon rootHandle kernel material index
    (evaluated_birth_full_support crypto world stop direction ordinal beacon rootHandle _ supported) sender

/-- The actual evaluated successful root birth stores the original role-selected chains and counters. -/
theorem evaluated_birth_root_kernel_fields (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (beacon : Bool)
    (kernel : Kernel) (material : Slot)
    (supported : some (RustM.ok kernel, material) ∈ support (simulateQ (evaluateCells crypto world stop direction ordinal)
      (simulateQ cellQueries (prepareBirth crypto beacon .root)))) :
    kernel.send_chain = (if beacon then (.beaconToServer, .lineage 0) else (.serverToBeacon, .lineage 1)) ∧
    kernel.receive_chain = (if beacon then (.serverToBeacon, .lineage 1) else (.beaconToServer, .lineage 0)) ∧
    kernel.control.send_sequence = (if beacon then 0#u64 else 1#u64) ∧
    kernel.control.receive_sequence = (if beacon then 1#u64 else 0#u64) :=
  birth_root_kernel_fields crypto beacon kernel material
    (evaluated_birth_full_support crypto world stop direction ordinal beacon .root _ supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_known_kernel_chains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_known_kernel_chains

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_lineage_sender_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_lineage_sender_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_full_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_full_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_hidden_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_hidden_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_lineage_sender_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_lineage_sender_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_root_kernel_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_root_kernel_fields

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_known_kernel_chains includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.post_birth_kernel_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_lineage_sender_root includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_known_kernel_chains, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_lineage_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_full_support includes [simulateQ_bind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_hidden_root includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_hidden_root, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_full_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_lineage_sender_root includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_lineage_sender_root, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_full_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_root_kernel_fields includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_root_kernel_fields, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_full_support]
