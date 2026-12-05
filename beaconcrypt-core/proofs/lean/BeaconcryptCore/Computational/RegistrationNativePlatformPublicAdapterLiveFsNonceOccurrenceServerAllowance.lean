-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceBeaconAllowance

/-! Physical Server allowance retains every original peer handle. A local updated peer pays only from its own entering sender potential; actual stored-AD routing supplies same-result query payment and physical-table frames internally. Outer publication and global root-birth allowance remain downstream. No new caller finiteness, size or frame promise is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage (Server)
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- An actually present peer's allowance is covered by the whole original physical Server table. -/
theorem server_allowance_peer_le (direction : Direction) (ordinal : Nat) (server : Server Kernel)
    (keyId : Std.U64) (peer : RawCtxGenericRoleStorage.Peer Kernel (Array U8 151#usize))
    (found : server.records.server.peers keyId = some peer) :
    sendPotential direction ordinal peer.kernel.send_chain ≤ serverAllowance direction ordinal (some server) := by
  have covered := peer_allowance_update direction ordinal server.records.server.peers keyId
    (some peer) none (sendPotential direction ordinal peer.kernel.send_chain) found (Nat.le_refl _)
  exact (Nat.le_add_right _ _).trans covered

/-- The actual putPeer update pays from the same original peer, retaining all other handles and actual raw attempts. -/
theorem server_allowance_put (direction : Direction) (ordinal : Nat) (server : Server Kernel)
    (keyId : Std.U64) (peer : RawCtxGenericRoleStorage.Peer Kernel (Array U8 151#usize))
    (next : Kernel) (attempts charge : Nat) (found : server.records.server.peers keyId = some peer)
    (paid : charge + sendPotential direction ordinal next.send_chain ≤ sendPotential direction ordinal peer.kernel.send_chain) :
    charge + serverAllowance direction ordinal
      (some ⟨server.sender, ⟨RawCtxGenericServer.putPeer server.records.server keyId peer next, attempts⟩⟩) ≤
      serverAllowance direction ordinal (some server) :=
  peer_allowance_update direction ordinal server.records.server.peers keyId (some peer)
    (some {peer with kernel := next}) charge found paid

/-- Literal selected peer and stored AD determine the physical Server's send charge; raw receive makes no selected seal. -/
noncomputable def serverQueryCharge (direction : Direction) (ordinal : Nat)
    (query : RawCtxServerMixed.SourceSpec.Domain) (server : Server Kernel) : Nat :=
  match query with
  | .inl (plaintext, keyId) => match server.records.server.peers keyId with
      | none => 0
      | some peer => ownerQueryCharge direction ordinal server.sender (.inl plaintext)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
            PqxdhRefinement.absBytes keyId peer server.records.rawAttempts)
  | .inr _ => 0

private theorem stored_server_send_run
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (plaintext : Pqxdh.Bytes) (keyId : Std.U64) (server : Server Kernel)
    (past : Frames) (before : State n source P KemSK) (counter : Nat) :
    (simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((Component.Records.serverRecords reserve PqxdhRefinement.absBytes (fun _ => server.sender)
        route decode (.inl (plaintext, keyId)) server.records).run past).run before))).run counter =
    match server.records.server.peers keyId with
    | none => pure ((((none, server.records), past), before), counter)
    | some peer => (fun actual => ((((actual.1.1.1.1,
        ⟨RawCtxGenericServer.putPeer server.records.server keyId peer actual.1.1.1.2.kernel,
          actual.1.1.1.2.rawAttempts⟩), actual.1.1.2), actual.1.2), actual.2)) <$>
        (simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
          ((((Component.Records.ownerHandler reserve server.sender (fun _ => none) (.inl plaintext)).run
            (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected PqxdhRefinement.absBytes keyId peer server.records.rawAttempts)).run past).run before))).run counter := by
  cases found : server.records.server.peers keyId with
  | none => simp only [Component.Records.serverRecords, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, found, StateT.run_pure, simulateQ_pure]
  | some peer => simp only [Component.Records.serverRecords, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, found, bind_pure_comp, simulateQ_map, StateT.run_map]

private theorem stored_server_receive_run
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (raw : Pqxdh.Bytes) (server : Server Kernel)
    (past : Frames) (before : State n source P KemSK) (counter : Nat) :
    (simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((Component.Records.serverRecords reserve PqxdhRefinement.absBytes (fun _ => server.sender)
        route decode (.inr raw) server.records).run past).run before))).run counter =
    match route raw with
    | none => pure ((((.None, {server.records with rawAttempts := server.records.rawAttempts + 1}), past), before), counter)
    | some keyId => match server.records.server.peers keyId with
      | none => pure ((((.None, {server.records with rawAttempts := server.records.rawAttempts + 1}), past), before), counter)
      | some peer => (fun actual => ((((actual.1.1.1.1,
          ⟨RawCtxGenericServer.putPeer server.records.server keyId peer actual.1.1.1.2.kernel,
            actual.1.1.1.2.rawAttempts⟩), actual.1.1.2), actual.1.2), actual.2)) <$>
          (simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
            ((((Component.Records.ownerHandler reserve (0#u64) decode (.inr raw)).run
              (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected PqxdhRefinement.absBytes keyId peer server.records.rawAttempts)).run past).run before))).run counter := by
  cases routed : route raw with
  | none => simp only [Component.Records.serverRecords, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed, StateT.run_pure, simulateQ_pure]
  | some keyId =>
    cases found : server.records.server.peers keyId with
    | none => simp only [Component.Records.serverRecords, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed, found, StateT.run_pure, simulateQ_pure]
    | some peer => simp only [Component.Records.serverRecords, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed, found, bind_pure_comp, simulateQ_map, StateT.run_map]

/-- The actual closed stored-AD Server query has its literal selected-peer charge, with every routing refusal retained. -/
theorem compiled_server_query_bound
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (server : Server Kernel)
    (past : Frames) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((((Component.Records.serverRecords reserve PqxdhRefinement.absBytes (fun _ => server.sender)
        route decode query).run server.records).run past).run before))).run counter).IsQueryBoundP
          (fun query => selectedSealQuery query = true) (serverQueryCharge direction ordinal query server) := by
  change ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
    (((Component.Records.serverRecords reserve PqxdhRefinement.absBytes (fun _ => server.sender)
      route decode query server.records).run past).run before))).run counter).IsQueryBoundP _ _
  cases query with
  | inl input =>
    rcases input with ⟨plaintext, keyId⟩
    cases found : server.records.server.peers keyId with
    | none =>
      rw [stored_server_send_run]
      simp only [found, serverQueryCharge]
      exact isQueryBoundP_pure _ _ _
    | some peer =>
      rw [stored_server_send_run]
      simp only [found, serverQueryCharge, isQueryBoundP_map_iff]
      exact compiled_owner_query_bound kdf world stop direction ordinal reserve server.sender (fun _ => none) (.inl plaintext)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected PqxdhRefinement.absBytes keyId peer server.records.rawAttempts) past before counter
  | inr raw =>
    cases routed : route raw with
    | none =>
      rw [stored_server_receive_run]
      simp only [routed, serverQueryCharge]
      exact isQueryBoundP_pure _ _ _
    | some keyId =>
      cases found : server.records.server.peers keyId with
      | none =>
        rw [stored_server_receive_run]
        simp only [routed, found, serverQueryCharge]
        exact isQueryBoundP_pure _ _ _
      | some peer =>
        rw [stored_server_receive_run]
        simp only [routed, found, serverQueryCharge, isQueryBoundP_map_iff]
        exact compiled_owner_query_bound kdf world stop direction ordinal reserve (0#u64) decode (.inr raw)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected PqxdhRefinement.absBytes keyId peer server.records.rawAttempts) past before counter

/-- SAME supported stored-AD Server result pays charge and its entire peer-family allowance and retains lower physical tables. -/
theorem compiled_server_query_paid
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (server : Server Kernel)
    (past : Frames) (before : State n source P KemSK) (counter : Nat)
    (result : (((RawCtxServerMixed.SourceSpec.Range query ×
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Records Kernel) × Frames) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((((Component.Records.serverRecords reserve PqxdhRefinement.absBytes (fun _ => server.sender)
        route decode query).run server.records).run past).run before))).run counter)) :
    serverQueryCharge direction ordinal query server +
      serverAllowance direction ordinal (some ⟨server.sender, result.1.1.1.2⟩) ≤ serverAllowance direction ordinal (some server) ∧
      physicalTables result.1.2 = physicalTables before := by
  change result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
    (((Component.Records.serverRecords reserve PqxdhRefinement.absBytes (fun _ => server.sender)
      route decode query server.records).run past).run before))).run counter) at supported
  cases query with
  | inl input =>
    rcases input with ⟨plaintext, keyId⟩
    rw [stored_server_send_run] at supported
    cases found : server.records.server.peers keyId with
    | none =>
      simp only [found, support_pure, Set.mem_singleton_iff] at supported
      subst result
      constructor
      · simpa only [serverQueryCharge, found, Nat.zero_add] using Nat.le_refl (serverAllowance direction ordinal (some server))
      · rfl
    | some peer =>
      simp only [found, support_map] at supported
      obtain ⟨actual, reached, rfl⟩ := supported
      have paid := compiled_owner_query_paid kdf world stop direction ordinal reserve server.sender (fun _ => none) (.inl plaintext)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected PqxdhRefinement.absBytes keyId peer server.records.rawAttempts) past before counter actual reached
      have totalPaid := server_allowance_put direction ordinal server keyId peer actual.1.1.1.2.kernel
        actual.1.1.1.2.rawAttempts _ found paid.1
      simp only [serverQueryCharge, found]
      exact ⟨totalPaid, paid.2⟩
  | inr raw =>
    rw [stored_server_receive_run] at supported
    cases routed : route raw with
    | none =>
      simp only [routed, support_pure, Set.mem_singleton_iff] at supported
      subst result
      constructor
      · simpa only [serverQueryCharge, Nat.zero_add, serverAllowance] using Nat.le_refl (serverAllowance direction ordinal (some server))
      · rfl
    | some keyId =>
      cases found : server.records.server.peers keyId with
      | none =>
        simp only [routed, found, support_pure, Set.mem_singleton_iff] at supported
        subst result
        constructor
        · simpa only [serverQueryCharge, Nat.zero_add, serverAllowance] using Nat.le_refl (serverAllowance direction ordinal (some server))
        · rfl
      | some peer =>
        simp only [routed, found, support_map] at supported
        obtain ⟨actual, reached, rfl⟩ := supported
        have paid := compiled_owner_query_paid kdf world stop direction ordinal reserve (0#u64) decode (.inr raw)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected PqxdhRefinement.absBytes keyId peer server.records.rawAttempts) past before counter actual reached
        have totalPaid := server_allowance_put direction ordinal server keyId peer actual.1.1.1.2.kernel
          actual.1.1.1.2.rawAttempts 0 found paid.1
        exact ⟨totalPaid, paid.2⟩

/-- Actual selected peer and empty-send admission bound Server charge by its complete entering peer family. -/
theorem server_query_charge_le (direction : Direction) (ordinal : Nat)
    (query : RawCtxServerMixed.SourceSpec.Domain) (server : Server Kernel) :
    serverQueryCharge direction ordinal query server ≤ serverAllowance direction ordinal (some server) := by
  cases query with
  | inr raw => exact Nat.zero_le _
  | inl input =>
    rcases input with ⟨plaintext, keyId⟩
    cases found : server.records.server.peers keyId with
    | none =>
      simp only [serverQueryCharge, found]
      exact Nat.zero_le _
    | some peer =>
      simp only [serverQueryCharge, found]
      change (if plaintext.isEmpty then 0 else sendCharge direction ordinal
        (RawCtxChainSend.normalBegin peer.kernel
          ⟨plaintext, keyId, server.sender, PqxdhRefinement.absBytes peer.metadata⟩)) ≤
        serverAllowance direction ordinal (some server)
      split
      · exact Nat.zero_le _
      · exact (normal_send_charge_le_potential direction ordinal peer.kernel _).trans
          (server_allowance_peer_le direction ordinal server keyId peer found)

/-- The complete actual stored-AD Server query inherits entering physical Server allowance without a caller budget. -/
theorem compiled_server_query_potential_bound
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (server : Server Kernel)
    (past : Frames) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((((Component.Records.serverRecords reserve PqxdhRefinement.absBytes (fun _ => server.sender)
        route decode query).run server.records).run past).run before))).run counter).IsQueryBoundP
          (fun query => selectedSealQuery query = true) (serverAllowance direction ordinal (some server)) :=
  (compiled_server_query_bound kdf world stop direction ordinal reserve route decode query server past before counter).mono
    (server_query_charge_le direction ordinal query server)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_allowance_peer_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_allowance_peer_le

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_allowance_put' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_allowance_put

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverQueryCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverQueryCharge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_query_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_query_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_query_paid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_query_paid

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_query_charge_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_query_charge_le

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_query_potential_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_query_potential_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_allowance_peer_le includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.peer_allowance_update]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_allowance_put includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.peer_allowance_update]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverQueryCharge includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ownerQueryCharge]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_query_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_query_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_query_paid includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_allowance_put]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_query_charge_le includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_allowance_peer_le]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_query_potential_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_query_bound]
