-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecordBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPublication
/-! The actual stored-AD Server and original inactive/established Beacon routes preserve the one-component-call and zero-direct-randomness bounds of their full opaque owner controller. Missing peers, failed sender decoding, inactive phases, attempted frames and selected stops are retained. Bounds follow from the literal saved AST, independently of cache or output-state equality. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRoutingBounds
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal (Frames)
open RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld (reserve)
open AdaptiveCtxDynamicKnownBounds (UniformRoute)
variable {n : Nat} {A B : Type}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (project : X → Y) (work : StateT S m X) (before : S) :
    (project <$> work) before = (fun result => (project result.1, result.2)) <$> work before :=
  StateT.run_map project work before

abbrev Base := StateT Frames (StateT Unit (OracleComp AdaptiveCtxDynamicKnownKeys.Spec))
noncomputable def Count (work : OracleComp AdaptiveCtxDynamicKnownKeys.Spec A) : Prop :=
  work.IsTotalQueryBound 1 ∧ work.IsQueryBoundP UniformRoute 0

private theorem pure_count (value : A) : Count (pure value) := ⟨by trivial, by trivial⟩
noncomputable def finish (work : OptionT Base A) (past : Frames) :
    OracleComp AdaptiveCtxDynamicKnownKeys.Spec ((Option A × Frames) × Unit) := (work.run.run past).run ()

/-- The complete original stored-AD route makes at most one CTX call and no direct uniform query, whether it finds a peer, rejects the raw route or reaches either full owner controller. -/
theorem server (source : FixedHkdfSha512NoSaltSource) (prior : Prior) (parent : Option Entry) (target : RootOutput)
    (nonce : NonceOutput) (next : RootOutput) (sender : U64)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.Records) (past : Frames) :
    Count (finish ((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.operation source
        (reserve (P := Unit) (E := Unit)) prior parent target nonce next)
      PqxdhRefinement.absBytes (fun _ => sender) route read query).run before) past) := by
  cases query with
  | inl input =>
    rcases input with ⟨plaintext, keyId⟩
    cases found : before.server.peers keyId with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, found,
        finish, StateT.run, OptionT.run_pure, StateT.monad_pure_def, StateT.pure]
      exact pure_count _
    | some peer =>
      have bounded := RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecordBounds.owner source prior parent target nonce next
        sender (fun _ => none) (.inl plaintext)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected PqxdhRefinement.absBytes keyId peer before.rawAttempts) past
      simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, found,
        bind_pure_comp, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.operation,
        finish, OptionT.run_map, OptionT.run_mk, StateT.run, map_apply, Functor.map_map, Count, IsTotalQueryBound, isQueryBound_map_iff, isQueryBoundP_map_iff] using bounded
  | inr raw =>
    cases routed : route raw with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed,
        finish, StateT.run, OptionT.run_pure, StateT.monad_pure_def, StateT.pure]
      exact pure_count _
    | some keyId =>
      cases found : before.server.peers keyId with
      | none =>
        simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed, found,
          finish, StateT.run, OptionT.run_pure, StateT.monad_pure_def, StateT.pure]
        exact pure_count _
      | some peer =>
        have bounded := RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecordBounds.owner source prior parent target nonce next
          (0#u64) read (.inr raw)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected PqxdhRefinement.absBytes keyId peer before.rawAttempts) past
        simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed, found,
          bind_pure_comp, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.operation,
          finish, OptionT.run_map, OptionT.run_mk, StateT.run, map_apply, Functor.map_map, Count, IsTotalQueryBound, isQueryBound_map_iff, isQueryBoundP_map_iff] using bounded

/-- Every original Beacon phase keeps the same allowance: an inactive send/receive is pure and an established phase executes one complete opaque owner controller. -/
theorem phase (source : FixedHkdfSha512NoSaltSource) (prior : Prior) (parent : Option Entry) (target : RootOutput)
    (nonce : NonceOutput) (next : RootOutput) (read : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.Phase × Nat) (past : Frames) :
    Count (finish ((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.phaseStep source
      (reserve (P := Unit) (E := Unit)) prior parent target nonce next read query).run before) past) := by
  cases current : before.1 with
  | inactive tag =>
    cases query <;>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.phaseStep,
        current, finish, StateT.run, OptionT.run_pure, StateT.monad_pure_def, StateT.pure] <;>
      exact pure_count _
  | established shell kernel =>
    have bounded := RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecordBounds.owner source prior parent target nonce next
      shell.identityKeyId read query
      ⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, (), before.2⟩ past
    simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.phaseStep,
      current, bind_pure_comp, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.operation,
      finish, OptionT.run_map, OptionT.run_mk, StateT.run, map_apply, Functor.map_map, Count,
      IsTotalQueryBound, isQueryBound_map_iff, isQueryBoundP_map_iff] using bounded

/-- The full World Server callback includes original missing-server/peer/refusal routes, whole mutable peer replacement and attempted-frame publication, with one CTX call and no direct uniform request. -/
theorem server_world (source : FixedHkdfSha512NoSaltSource) (prior : Prior) (parent : Option Entry) (target : RootOutput)
    (nonce : NonceOutput) (next : RootOutput) (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.State n) :
    Count ((((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.serverStep source
      (reserve (P := Unit) (E := Unit)) prior parent target nonce next route read query).run before).run).run ()) := by
  cases stored : before.server with
  | none =>
    cases query <;>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.serverStep,
        stored, StateT.run, OptionT.run_pure, StateT.monad_pure_def, StateT.pure] <;>
      exact pure_count _
  | some storedServer =>
    have bounded := server source prior parent target nonce next storedServer.sender route read query storedServer.records []
    simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.serverStep,
      stored, finish, StateT.run, OptionT.run_mk, StateT.run_bind, StateT.run_pure, bind_pure_comp, map_apply, Functor.map_map,
      Count, IsTotalQueryBound, isQueryBound_map_iff, isQueryBoundP_map_iff] using bounded

/-- The full World Beacon callback preserves actual public-owner routing, phase/raw counters and attempted-frame history without adding a component call or uniform query. -/
theorem beacon_world (source : FixedHkdfSha512NoSaltSource) (prior : Prior) (parent : Option Entry) (target : RootOutput)
    (nonce : NonceOutput) (next : RootOutput) (read : RawCtxReceive.FrameDecoder) (owner : Nat)
    (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.State n) :
    Count ((((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.beaconStep source
      (reserve (P := Unit) (E := Unit)) prior parent target nonce next read owner query).run before).run).run ()) := by
  cases found : before.owners[owner]? with
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.beaconStep,
      found, StateT.run, OptionT.run_pure, StateT.monad_pure_def, StateT.pure]
    exact pure_count _
  | some current =>
    have bounded := phase source prior parent target nonce next read query (current, before.ownerRaw owner) []
    simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.beaconStep,
      found, finish, StateT.run, OptionT.run_mk, StateT.run_bind, StateT.run_pure, bind_pure_comp, map_apply, Functor.map_map,
      Count, IsTotalQueryBound, isQueryBound_map_iff, isQueryBoundP_map_iff] using bounded

/-- Complete original CBOR admission, both stored-AD Server routes and both public Beacon routes retain the same one-component/zero-direct-uniform allowance. -/
theorem record (source : FixedHkdfSha512NoSaltSource) (prior : Prior) (parent : Option Entry) (target : RootOutput)
    (nonce : NonceOutput) (next : RootOutput) (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.State n) :
    Count ((((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.guarded
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.handler source
        (reserve (P := Unit) (E := Unit)) prior parent target nonce next route read) (.inr (.inr query))).run before).run).run ()) := by
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query))
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldGuard.shell before) with
  | some reply =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.guarded, refused,
      StateT.run, OptionT.run_pure, StateT.monad_pure_def, StateT.pure]
    exact pure_count _
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.guarded, refused, StateT.run]
    cases query with
    | inl query => cases query with
      | inl input => exact server_world source prior parent target nonce next route read (.inl input) before
      | inr raw => exact server_world source prior parent target nonce next route read (.inr raw) before
    | inr query => rcases query with ⟨owner, query⟩; cases query with
      | inl plaintext => exact beacon_world source prior parent target nonce next read owner (.inl plaintext) before
      | inr raw => exact beacon_world source prior parent target nonce next read owner (.inr raw) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRoutingBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRoutingBounds.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRoutingBounds.server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRoutingBounds.phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRoutingBounds.phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRoutingBounds.server_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRoutingBounds.server_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRoutingBounds.beacon_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRoutingBounds.beacon_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRoutingBounds.record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRoutingBounds.record
