-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting

/-! The complete original record send performs its actual finite KDF/seal execution on the selected directional lineage. Its full callback and publication accounting retains zero-seal refusals, every writer outcome and the same reached native and lower states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts countCtx)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK R E I : Type} {base : OracleSpec I}
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (change : X → Y) (work : StateT S m X) (before : S) :
    (change <$> work) before = (fun actual => (change actual.1, actual.2)) <$> work before := by
  change (change <$> work).run before = _
  rw [StateT.run_map]
  rfl

variable [primitive : AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
variable (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (position : Nat)

private theorem program_run (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (decode : RawDecoder) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (start : RawCtxChainSend.Start RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH RawCtxSelectedMessageKey.Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (lower : Nat × (R × Counts)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
      (countCtx implementation)) (((simulateQ (Records.sendLabels decode reserve)
        (RawCtxChainSend.program (Output := RawCtxSourceSend.Encrypted) start)).run past).run before)).run lower =
      (match start with
      | .exhausted entry _ => pure ((((entry, none), past), before), lower)
      | .requested pending => do
          let derived ← (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
            (countCtx implementation)) (((Records.frameDerive pending.request).run past).run before)).run lower
          let ready := RawCtxChainSend.ready pending derived.1.1.1
          let sealed ← (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
            (countCtx implementation)) (((Records.sendSeal decode reserve ready).run derived.1.1.2).run derived.1.2)).run derived.2
          pure ((((ready.advanced, sealed.1.1.1), sealed.1.1.2), sealed.1.2), sealed.2)) := by
  cases start with
  | exhausted entry context => simp only [RawCtxChainSend.program, simulateQ_pure, StateT.run_pure]
  | requested pending =>
      simp only [RawCtxChainSend.program, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
        Records.sendLabels, StateT.run_bind, StateT.run_pure]
      rfl

/-- The complete original send at the selected lineage emits at most one selected seal, no known-key seal and only paired attempted frames. -/
theorem send_counts (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (decode : RawDecoder) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (selected : entry.send_chain = (direction, .lineage position))
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (lower : Nat × (R × Counts))
    (result : (((Kernel × Option RawCtxSourceSend.Encrypted) ×
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) × State n source P KemSK) ×
        (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) (((Records.send decode reserve entry context).run past).run before)).run lower)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2 = (lower.2.2.1 + hits, lower.2.2.2) ∧
      result.1.1.2.length ≤ past.length + hits ∧
      result.1.2.1.1.server.world.world.produced = before.1.1.server.world.world.produced := by
  rw [Records.send, RawCtxChainSend.execute, program_run] at reached
  rcases RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.send_admission entry context with
    ⟨other, exhausted⟩ | ⟨pending, requested, _, request, _⟩
  · rw [exhausted] at reached
    simp only [support_pure, Set.mem_singleton_iff] at reached
    subst result
    exact ⟨0, Nat.zero_le _, rfl, Nat.le_refl _, rfl⟩
  · rw [requested] at reached
    dsimp only at reached
    have chosen : pending.request = (direction, .lineage position) := request.trans selected
    rw [chosen, RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.frame_derive_run, pure_bind] at reached
    obtain ⟨nonce, hidden⟩ :=
      (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.slot_hidden_iff cfg.setup.source world
        direction direction position position).mpr ⟨rfl, rfl⟩
    simp only [mem_support_bind_iff] at reached
    obtain ⟨sealed, called, returned⟩ := reached
    simp only [support_pure, Set.mem_singleton_iff] at returned
    subst result
    exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.send_seal_counts
      cfg world stop direction position implementation decode reserve _ nonce hidden past (Records.chargeNative .kdf before) lower sealed called

/-- The actual optional owner send retains empty-input refusal and carries the same complete selected-send bill. -/
theorem owner_counts {Metadata : Type}
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : U64) (plaintext : Pqxdh.Bytes) (owner : Records.RecordOwner Metadata)
    (selected : owner.kernel.send_chain = (direction, .lineage position))
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (lower : Nat × (R × Counts))
    (result : (((Option RawCtxSourceSend.Encrypted × Records.RecordOwner Metadata) ×
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) × State n source P KemSK) ×
        (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((((RawCtxChainOwner.sendOwner (Records.ownerCalls reserve) sender plaintext).run owner).run past).run before)).run lower)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2 = (lower.2.2.1 + hits, lower.2.2.2) ∧
      result.1.1.2.length ≤ past.length + hits ∧
      result.1.2.1.1.server.world.world.produced = before.1.1.server.world.world.produced := by
  by_cases empty : plaintext.isEmpty = true
  · simp only [RawCtxChainOwner.sendOwner, StateT.run, empty, ite_true] at reached
    subst result
    exact ⟨0, Nat.zero_le _, rfl, Nat.le_refl _, rfl⟩
  · simp only [RawCtxChainOwner.sendOwner, StateT.run, empty, Bool.false_eq_true, ite_false,
      Records.ownerCalls, bind_pure_comp, map_apply, simulateQ_map, support_map] at reached
    obtain ⟨actual, called, rfl⟩ := reached
    exact send_counts cfg world stop direction position implementation RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
      reserve owner.kernel _ selected past before lower actual called

/-- The actual stored Server lookup computes its owner internally and adds no seal or frame outside that same send. -/
theorem server_records_counts {Metadata PeerMetadata : Type}
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (plaintext : Pqxdh.Bytes) (keyId : U64) (state : Records.RecordServer Metadata PeerMetadata)
    (selected : ∀ peer, state.server.peers keyId = some peer → peer.kernel.send_chain = (direction, .lineage position))
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (lower : Nat × (R × Counts))
    (result : (((Option RawCtxSourceSend.Encrypted × Records.RecordServer Metadata PeerMetadata) ×
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) × State n source P KemSK) ×
        (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((((Records.serverRecords reserve associatedData sender route decode (.inl (plaintext, keyId))).run state).run past).run before)).run lower)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2 = (lower.2.2.1 + hits, lower.2.2.2) ∧
      result.1.1.2.length ≤ past.length + hits ∧
      result.1.2.1.1.server.world.world.produced = before.1.1.server.world.world.produced := by
  change result ∈ support ((simulateQ
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
      (countCtx implementation)) (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send
        (Records.ownerHandler reserve) associatedData sender plaintext keyId state).run past).run before)).run lower) at reached
  cases found : state.server.peers keyId with
  | none =>
      rw [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, found] at reached
      change result ∈ support (pure ((((none, state), past), before), lower) : ProbComp _) at reached
      simp only [support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨0, Nat.zero_le _, rfl, Nat.le_refl _, rfl⟩
  | some peer =>
      rw [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, found] at reached
      simp only [bind_pure_comp, StateT.run_map, simulateQ_map, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      exact owner_counts cfg world stop direction position implementation reserve (sender state.server.metadata) plaintext
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected associatedData keyId peer state.rawAttempts)
        (selected peer found) past before lower actual called

/-- The actual physical Beacon phase selects the same stored owner and adds no call around its original send. -/
theorem beacon_records_counts
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (decode : RawCtxReceive.FrameDecoder)
    (plaintext : Pqxdh.Bytes) (state : Records.RecordBeacon)
    (selected : ∀ shell entry, state.1 = .established shell entry → entry.send_chain = (direction, .lineage position))
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (lower : Nat × (R × Counts))
    (result : (((Option RawCtxSourceSend.Encrypted × Records.RecordBeacon) ×
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) × State n source P KemSK) ×
        (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((((Records.beaconRecords reserve decode (.inl plaintext)).run state).run past).run before)).run lower)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2 = (lower.2.2.1 + hits, lower.2.2.2) ∧
      result.1.1.2.length ≤ past.length + hits ∧
      result.1.2.1.1.server.world.world.produced = before.1.1.server.world.world.produced := by
  cases phase : state.1 with
  | inactive previous =>
      simp only [Records.beaconRecords, RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler,
        StateT.run, phase] at reached
      change result ∈ support (pure ((((none, state), past), before), lower) : ProbComp _) at reached
      simp only [support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨0, Nat.zero_le _, rfl, Nat.le_refl _, rfl⟩
  | established shell entry =>
      simp only [Records.beaconRecords, RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler,
        StateT.run, phase, bind_pure_comp, map_apply, simulateQ_map, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      exact owner_counts cfg world stop direction position implementation reserve shell.identityKeyId plaintext
        ⟨entry, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, (), state.2⟩
        (selected shell entry phase) past before lower actual called

omit primitive in
/-- Actual Server publication appends exactly every returned attempted frame to the same reached journal. -/
theorem publish_server_length (sender : U64)
    (storage : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Records Kernel)
    (tag : PqxdhDeploymentInterface.FrameTag)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    (Records.publishServerRecord sender storage tag frames before).1.1.server.world.world.produced.length =
      before.1.1.server.world.world.produced.length + frames.length := by
  change (before.1.1.server.world.world.produced ++ frames.map (fun frame => (tag, frame))).length = _
  rw [List.length_append, List.length_map]

omit primitive in
/-- Actual Beacon publication appends the same returned frames, independently of its owner-table update. -/
theorem publish_beacon_length (owner : Nat) (storage : Records.RecordBeacon)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    (Records.publishBeaconRecord owner storage frames before).1.1.server.world.world.produced.length =
      before.1.1.server.world.world.produced.length + frames.length := by
  change (before.1.1.server.world.world.produced ++ frames.map (fun frame => (PqxdhDeploymentNative.beaconTag owner, frame))).length = _
  rw [List.length_append, List.length_map]


/-- The actual physical Server send publishes only the frames paired with its selected seal. -/
theorem server_step_counts
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (plaintext : Pqxdh.Bytes) (keyId : U64) (before : State n source P KemSK)
    (selected : ∀ entry, kernel (.serverPeer keyId) before.1.1 = some entry →
      entry.send_chain = (direction, .lineage position))
    (lower : Nat × (R × Counts)) (result : (Option RawCtxSourceSend.Encrypted × State n source P KemSK) × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((Records.serverRecordStep reserve route decode (.inl (plaintext, keyId))).run before)).run lower)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2 = (lower.2.2.1 + hits, lower.2.2.2) ∧
      result.1.2.1.1.server.world.world.produced.length ≤ before.1.1.server.world.world.produced.length + hits := by
  cases found : before.1.1.server.world.world.server with
  | none =>
      simp only [Records.serverRecordStep, StateT.run, found] at reached
      change result ∈ support (pure ((none, before), lower) : ProbComp _) at reached
      simp only [support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨0, Nat.zero_le _, rfl, Nat.le_refl _⟩
  | some server =>
      simp only [Records.serverRecordStep, StateT.run, found, map_apply, simulateQ_map, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      have chosen : ∀ peer, server.records.server.peers keyId = some peer →
          peer.kernel.send_chain = (direction, .lineage position) := by
        intro peer atPeer
        apply selected peer.kernel
        simp only [kernel, found, Option.bind_some, atPeer, Option.map_some]
      obtain ⟨hits, cap, counts, frames, journal⟩ := server_records_counts cfg world stop direction position
        implementation reserve PqxdhRefinement.absBytes (fun _ => server.sender) route decode plaintext keyId
        server.records chosen [] before lower actual called
      refine ⟨hits, cap, counts, ?_⟩
      rw [publish_server_length, journal]
      simpa only [List.length_nil, Nat.zero_add] using Nat.add_le_add_left frames before.1.1.server.world.world.produced.length

/-- The actual physical Beacon send keeps missing and inactive owners and publishes the same selected-send bill. -/
theorem beacon_step_counts
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (owner : Nat) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK)
    (selected : ∀ shell entry, before.1.1.server.world.world.owners[owner]? = some (.established shell entry) →
      entry.send_chain = (direction, .lineage position))
    (lower : Nat × (R × Counts)) (result : (Option RawCtxSourceSend.Encrypted × State n source P KemSK) × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((Records.beaconRecordStep reserve decode owner (.inl plaintext)).run before)).run lower)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2 = (lower.2.2.1 + hits, lower.2.2.2) ∧
      result.1.2.1.1.server.world.world.produced.length ≤ before.1.1.server.world.world.produced.length + hits := by
  cases found : before.1.1.server.world.world.owners[owner]? with
  | none =>
      simp only [Records.beaconRecordStep, StateT.run, found] at reached
      change result ∈ support (pure ((none, before), lower) : ProbComp _) at reached
      simp only [support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨0, Nat.zero_le _, rfl, Nat.le_refl _⟩
  | some phase =>
      simp only [Records.beaconRecordStep, StateT.run, found, map_apply, simulateQ_map, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      have chosen : ∀ shell entry, phase = .established shell entry →
          entry.send_chain = (direction, .lineage position) := by
        intro shell entry atEntry
        apply selected shell entry
        rw [found, atEntry]
      obtain ⟨hits, cap, counts, frames, journal⟩ := beacon_records_counts cfg world stop direction position
        implementation reserve decode plaintext (phase, before.1.1.server.world.world.ownerRaw owner)
        chosen [] before lower actual called
      refine ⟨hits, cap, counts, ?_⟩
      rw [publish_beacon_length, journal]
      simpa only [List.length_nil, Nat.zero_add] using Nat.add_le_add_left frames before.1.1.server.world.world.produced.length


/-- The original public Server size guard retains zero-seal refusal and otherwise the actual selected physical send bill. -/
theorem guarded_server_counts
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (plaintext : Pqxdh.Bytes) (keyId : U64) (before : State n source P KemSK)
    (selected : ∀ entry, kernel (.serverPeer keyId) before.1.1 = some entry →
      entry.send_chain = (direction, .lineage position))
    (lower : Nat × (R × Counts)) (result : (Option RawCtxSourceSend.Encrypted × State n source P KemSK) × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((Records.guardedRecordWord reserve route decode (.inl (.inl (plaintext, keyId)))).run before)).run lower)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2 = (lower.2.2.1 + hits, lower.2.2.2) ∧
      result.1.2.1.1.server.world.world.produced.length ≤ before.1.1.server.world.world.produced.length + hits := by
  dsimp only [Records.guardedRecordWord, StateT.run] at reached
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr (.inl (.inl (plaintext, keyId)))))
      (Records.recordShell before.1.1.server.world.world) with
  | none =>
      simp only [refused] at reached
      exact server_step_counts cfg world stop direction position implementation reserve route decode
        plaintext keyId before selected lower result reached
  | some reply =>
      simp only [refused] at reached
      change result ∈ support (pure ((reply, before), lower) : ProbComp _) at reached
      simp only [support_pure] at reached
      subst result
      exact ⟨0, Nat.zero_le _, rfl, Nat.le_refl _⟩

/-- The original public Beacon size guard retains its own refusal without strengthening admission or seal presence. -/
theorem guarded_beacon_counts
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (owner : Nat) (plaintext : Pqxdh.Bytes) (before : State n source P KemSK)
    (selected : ∀ shell entry, before.1.1.server.world.world.owners[owner]? = some (.established shell entry) →
      entry.send_chain = (direction, .lineage position))
    (lower : Nat × (R × Counts)) (result : (Option RawCtxSourceSend.Encrypted × State n source P KemSK) × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((Records.guardedRecordWord reserve route decode (.inr (owner, .inl plaintext))).run before)).run lower)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2 = (lower.2.2.1 + hits, lower.2.2.2) ∧
      result.1.2.1.1.server.world.world.produced.length ≤ before.1.1.server.world.world.produced.length + hits := by
  dsimp only [Records.guardedRecordWord, StateT.run] at reached
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr (.inr (owner, .inl plaintext))))
      (Records.recordShell before.1.1.server.world.world) with
  | none =>
      simp only [refused] at reached
      exact beacon_step_counts cfg world stop direction position implementation reserve decode
        owner plaintext before selected lower result reached
  | some reply =>
      simp only [refused] at reached
      change result ∈ support (pure ((reply, before), lower) : ProbComp _) at reached
      simp only [support_pure] at reached
      subst result
      exact ⟨0, Nat.zero_le _, rfl, Nat.le_refl _⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.send_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.send_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.send_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.send_seal_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.owner_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.owner_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.owner_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.send_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.server_records_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.server_records_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.server_records_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.owner_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.beacon_records_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.beacon_records_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.beacon_records_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.owner_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.publish_server_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.publish_server_length

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.publish_server_length includes [
  List.length_append]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.publish_beacon_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.publish_beacon_length

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.publish_beacon_length includes [
  List.length_append]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.server_step_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.server_step_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.server_step_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.server_records_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.beacon_step_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.beacon_step_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.beacon_step_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.beacon_records_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.guarded_server_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.guarded_server_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.guarded_server_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.server_step_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.guarded_beacon_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.guarded_beacon_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.guarded_beacon_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.beacon_step_counts]
