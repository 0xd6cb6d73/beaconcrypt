-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReceive

/-! The original stored-AD record controller keeps every Server peer sending counter positive. Actual generic send/receive laws supply owner preservation for every typed Cell/CTX reply; the actual stored peer update then restores the same reached kernel and complete peer family. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecord
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot (Kernel State ServiceM)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata PeerMetadata : Type}

private theorem nested_result {J I A S T : Type} {spec : OracleSpec J} {base : OracleSpec I}
    (implementation : QueryImpl spec (StateT S (StateT T (OracleComp base))))
    (work : OracleComp spec A) (outer : S) (inner : T) (result : (A × S) × T)
    (reached : result ∈ support (((simulateQ implementation work).run outer).run inner)) :
    result.1.1 ∈ support work := by
  apply OracleComp.support_simulateQ_run'_subset implementation.flattenStateT work (outer, inner)
  rw [StateT.run'_eq, OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, Functor.map_map, support_map]
  exact ⟨result, reached, rfl⟩

private theorem receive_counter (kernel : Kernel) (target : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK)
    (result : ((Kernel × core.option.Option RawCtxWholeOwner.Decrypted) × Frames) × State n source P KemSK)
    (reached : result ∈ support (((receive kernel target context).run past).run before)) :
    result.1.1.1.control.send_sequence = kernel.control.send_sequence :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReceive.counter kernel target context result.1.1
    (nested_result receiveLabels (RawCtxChainReceive.execute kernel target context) past before result reached)

private theorem send_counter (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (kernel : Kernel) (context : RawCtxSourceSend.SealContext) (past : Frames) (before : State n source P KemSK)
    (result : ((Kernel × Option RawCtxSourceSend.Encrypted) × Frames) × State n source P KemSK)
    (reached : result ∈ support (((send RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
      reserve kernel context).run past).run before)) :
    kernel.control.send_sequence.val ≤ result.1.1.1.control.send_sequence.val :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSend.counter kernel context result.1.1
    (nested_result (sendLabels RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder reserve)
      (RawCtxChainSend.execute kernel context) past before result reached)

private theorem send_owner_run {K M : Type} {m : Type → Type} [Monad m]
    (calls : RawCtxChainOwner.Calls K m) (sender : Std.U64) (plaintext : Pqxdh.Bytes)
    (original : RawCtxChainOwner.State K M) :
    (RawCtxChainOwner.sendOwner calls sender plaintext).run original =
      (if plaintext.isEmpty then pure (none, original) else do
        let result ← calls.send original.kernel ⟨plaintext, original.expectedSender, sender, original.associatedData⟩
        pure (result.2, {original with kernel := result.1})) := rfl

private theorem raw_owner_run {K M : Type} {m : Type → Type} [Monad m]
    (calls : RawCtxChainOwner.Calls K m) (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes)
    (original : RawCtxChainOwner.State K M) :
    (RawCtxChainOwner.rawReceive calls decode raw).run original =
      (if raw.isEmpty then pure (RawCtxChainOwner.publish original (original.kernel, .None)) else
      match decode raw with
      | none => pure (RawCtxChainOwner.publish original (original.kernel, .None))
      | some frame => if RawCtxReceive.ValidFrame original.expectedSender original.associatedData frame then do
          let result ← calls.receive original.kernel frame.sequence ⟨raw, frame, original.associatedData⟩
          pure (RawCtxChainOwner.publish original result)
        else pure (RawCtxChainOwner.publish original (original.kernel, .None))) := rfl

/-- The actual public mixed owner controller preserves the sending-counter lower bound through every rejection and optional callback result. -/
theorem owner (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (original : RecordOwner Metadata) (past : Frames) (before : State n source P KemSK)
    (result : ((RawCtxMixedOwner.SourceSpec.Range query × RecordOwner Metadata) × Frames) × State n source P KemSK)
    (reached : result ∈ support ((((ownerHandler reserve sender decode query).run original).run past).run before)) :
    original.kernel.control.send_sequence.val ≤ result.1.1.2.kernel.control.send_sequence.val := by
  cases query with
  | inl plaintext =>
      change result ∈ support ((((RawCtxChainOwner.sendOwner (ownerCalls reserve) sender plaintext).run original).run past).run before) at reached
      rw [send_owner_run] at reached
      by_cases empty : plaintext.isEmpty = true
      · simp only [empty,
          ite_true, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
        subst result
        exact le_refl _
      · simp only [empty,
          Bool.false_eq_true, ite_false, ownerCalls, bind_pure_comp, StateT.run_map, support_map] at reached
        obtain ⟨actual, called, rfl⟩ := reached
        exact send_counter reserve original.kernel _ past before actual called
  | inr raw =>
      change result ∈ support ((((RawCtxChainOwner.rawReceive (ownerCalls reserve) decode raw).run original).run past).run before) at reached
      rw [raw_owner_run] at reached
      by_cases empty : raw.isEmpty = true
      · simp only [empty,
          ite_true, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
        subst result
        exact le_refl _
      · cases decoded : decode raw with
        | none =>
            simp only [empty,
              Bool.false_eq_true, ite_false, decoded, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
            subst result
            exact le_refl _
        | some frame =>
            by_cases valid : RawCtxReceive.ValidFrame original.expectedSender original.associatedData frame
            · simp only [empty,
                Bool.false_eq_true, ite_false, decoded, valid, ite_true, ownerCalls, bind_pure_comp,
                StateT.run_map, support_map] at reached
              obtain ⟨actual, called, rfl⟩ := reached
              exact le_of_eq (congrArg UScalar.val (receive_counter original.kernel frame.sequence _ past before actual called)).symm
            · simp only [empty,
                Bool.false_eq_true, ite_false, decoded, valid, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
              subst result
              exact le_refl _

/-- Every stored actual Slot-typed Server peer has positive sending depth. -/
def PeerFloor (server : RawCtxGenericRoleStorage.Server Kernel Metadata PeerMetadata) : Prop :=
  ∀ identifier peer, server.peers identifier = some peer → 1 ≤ peer.kernel.control.send_sequence.val

private theorem put (original : RawCtxGenericRoleStorage.Server Kernel Metadata PeerMetadata)
    (held : PeerFloor original) (identifier : Std.U64) (peer : RawCtxGenericRoleStorage.Peer Kernel PeerMetadata)
    (kernel : Kernel) (valid : 1 ≤ kernel.control.send_sequence.val) :
    PeerFloor (RawCtxGenericServer.putPeer original identifier peer kernel) := by
  intro other current found
  by_cases same : other = identifier
  · subst other
    simp [RawCtxGenericServer.putPeer] at found
    subst current
    exact valid
  · exact held other current (by
      simpa only [RawCtxGenericServer.putPeer, Function.update_of_ne same] using found)

/-- The actual stored-AD Server dispatcher preserves the floor of every peer, including missing routes, failed openings and failed sends. -/
theorem server (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (original : RecordServer Metadata PeerMetadata)
    (held : PeerFloor original.server) (past : Frames) (before : State n source P KemSK)
    (result : ((RawCtxServerMixed.SourceSpec.Range query × RecordServer Metadata PeerMetadata) × Frames) × State n source P KemSK)
    (reached : result ∈ support ((((serverRecords reserve associatedData sender route decode query).run original).run past).run before)) :
    PeerFloor result.1.1.2.server := by
  cases query with
  | inl request =>
      change result ∈ support (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send
        (ownerHandler reserve) associatedData sender request.1 request.2 original).run past).run before) at reached
      cases selected : original.server.peers request.2 with
      | none =>
          simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, selected,
            StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact held
      | some peer =>
          simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, selected,
            bind_pure_comp, StateT.run_map, support_map] at reached
          obtain ⟨actual, called, rfl⟩ := reached
          exact put original.server held request.2 peer actual.1.1.2.kernel
            ((held request.2 peer selected).trans (owner reserve (sender original.server.metadata) (fun _ => none)
              (.inl request.1) _ past before actual called))
  | inr raw =>
      change result ∈ support (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive
        (ownerHandler reserve) associatedData route decode raw original).run past).run before) at reached
      cases routed : route raw with
      | none =>
          simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed,
            StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact held
      | some identifier =>
          cases selected : original.server.peers identifier with
          | none =>
              simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed, selected,
                StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
              subst result
              exact held
          | some peer =>
              simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed, selected,
                bind_pure_comp, StateT.run_map, support_map] at reached
              obtain ⟨actual, called, rfl⟩ := reached
              exact put original.server held identifier peer actual.1.1.2.kernel
                ((held identifier peer selected).trans (owner reserve 0#u64 decode (.inr raw)
                  _ past before actual called))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecord.owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecord.owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecord.PeerFloor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecord.PeerFloor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecord.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecord.server

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecord.owner includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSend.counter, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReceive.counter]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecord.PeerFloor excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecord.server includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecord.owner]
