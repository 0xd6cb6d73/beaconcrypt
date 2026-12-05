-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend

/-! The original public record and low adapters retain the selected-send accounting through actual masks, public owner routing and ordered observations. Every original refusal remains a zero-seal result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting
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


/-- The public Server command retains the original reached-state mask without changing the selected-send bill. -/
theorem server_counts
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (plaintext : Pqxdh.Bytes) (keyId : U64) (before : State n source P KemSK)
    (selected : ∀ entry, kernel (.serverPeer keyId) before.1.1 = some entry →
      entry.send_chain = (direction, .lineage position))
    (lower : Nat × (R × Counts)) (result : (Option RawCtxSourceSend.Encrypted × State n source P KemSK) × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((Records.recordQueries reserve route decode (.inl (.inl (plaintext, keyId)))).run before)).run lower)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2 = (lower.2.2.1 + hits, lower.2.2.2) ∧
      result.1.2.1.1.server.world.world.produced.length ≤ before.1.1.server.world.world.produced.length + hits := by
  simp only [Records.recordQueries, Component.finishNative, StateT.run, simulateQ_map,
    map_apply, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.guarded_server_counts
    cfg world stop direction position implementation reserve route decode plaintext keyId before selected lower actual called

/-- The public Beacon route derives its physical selected owner from the same entering getter and retains Get's original mask. -/
theorem beacon_counts
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (owner : Nat) (plaintext : Pqxdh.Bytes) (before : State n source P KemSK)
    (selected : ∀ entry, kernel (.beacon owner) before.1.1 = some entry →
      entry.send_chain = (direction, .lineage position))
    (lower : Nat × (R × Counts)) (result : (Option RawCtxSourceSend.Encrypted × State n source P KemSK) × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((Records.recordQueries reserve route decode (.inr (owner, .inl plaintext))).run before)).run lower)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2 = (lower.2.2.1 + hits, lower.2.2.2) ∧
      result.1.2.1.1.server.world.world.produced.length ≤ before.1.1.server.world.world.produced.length + hits := by
  simp only [Records.recordQueries, StateT.run_bind, get_native_run, pure_bind] at reached
  cases found : before.1.1.beacons[owner]? with
  | none =>
      simp only [maskNative, found] at reached
      change result ∈ support (pure ((none, ((maskNative before.1.1, before.1.2), before.2)), lower) : ProbComp _) at reached
      simp only [support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨0, Nat.zero_le _, rfl, Nat.le_refl _⟩
  | some publicOwner =>
      simp only [maskNative, found] at reached
      change result ∈ support ((simulateQ
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
          (countCtx implementation)) ((Component.finishNative
          (Records.guardedRecordWord reserve route decode (.inr (publicOwner.worldOwner, .inl plaintext)))).run
          ((maskNative before.1.1, before.1.2), before.2))).run lower) at reached
      simp only [Component.finishNative, StateT.run, simulateQ_map, map_apply, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      have chosen : ∀ shell entry, before.1.1.server.world.world.owners[publicOwner.worldOwner]? = some (.established shell entry) →
          entry.send_chain = (direction, .lineage position) := by
        intro shell entry atEntry
        apply selected entry
        simp only [kernel, found, Option.bind_some, atEntry]
      exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.guarded_beacon_counts
        cfg world stop direction position implementation reserve route decode publicOwner.worldOwner plaintext
        ((maskNative before.1.1, before.1.2), before.2) chosen lower actual called


/-- The original typed Server send keeps its ordered observations and the complete selected-send accounting. -/
theorem typed_server_counts
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (rootIndex : Nat) (exposed : Bool) (plaintext : Pqxdh.Bytes) (keyId : U64)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (selected : ∀ entry, kernel (.serverPeer keyId) before.2.1.1 = some entry →
      entry.send_chain = (direction, .lineage position))
    (lower : Nat × (R × Counts))
    (result : (Option RawCtxSourceSend.Encrypted × (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((Commands.typedQueries cfg rootIndex exposed (.inr (.serverSend keyId plaintext))).run before)).run lower)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2 = (lower.2.2.1 + hits, lower.2.2.2) ∧
      result.1.2.2.1.1.server.world.world.produced.length ≤ before.2.1.1.server.world.world.produced.length + hits := by
  change result ∈ support ((simulateQ
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
      (countCtx implementation)) ((Commands.liftObserved
        (Records.recordQueries cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inl (.inl (plaintext, keyId))))).run before)).run lower) at reached
  simp only [Commands.lift_observed_run, simulateQ_map, StateT.run_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact server_counts cfg world stop direction position implementation cfg.reserveFrame cfg.route
    (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead plaintext keyId before.2 selected lower actual called

/-- The original typed Beacon send uses its actual public owner route and retains every original outcome. -/
theorem typed_beacon_counts
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (rootIndex : Nat) (exposed : Bool) (owner : Nat) (plaintext : Pqxdh.Bytes)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (selected : ∀ entry, kernel (.beacon owner) before.2.1.1 = some entry →
      entry.send_chain = (direction, .lineage position))
    (lower : Nat × (R × Counts))
    (result : (Option RawCtxSourceSend.Encrypted × (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((Commands.typedQueries cfg rootIndex exposed (.inr (.beaconSend owner plaintext))).run before)).run lower)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2 = (lower.2.2.1 + hits, lower.2.2.2) ∧
      result.1.2.2.1.1.server.world.world.produced.length ≤ before.2.1.1.server.world.world.produced.length + hits := by
  change result ∈ support ((simulateQ
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
      (countCtx implementation)) ((Commands.liftObserved
        (Records.recordQueries cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inr (owner, .inl plaintext)))).run before)).run lower) at reached
  simp only [Commands.lift_observed_run, simulateQ_map, StateT.run_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact beacon_counts cfg world stop direction position implementation cfg.reserveFrame cfg.route
    (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead owner plaintext before.2 selected lower actual called


/-- The actual public Server low send preserves its full reply, ordered observations and selected-send bill. -/
theorem low_server_public_counts
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (rootIndex parsed : Nat) (keyId : U64) (plaintext : Slice U8) (before : State n source P KemSK)
    (selected : ∀ entry, kernel (.serverPeer keyId) before.1.1 = some entry →
      entry.send_chain = (direction, .lineage position))
    (lower : Nat × (R × Counts))
    (result : ((Option RawCtxSourceSend.Encrypted × List (Option CellService.Handle)) × State n source P KemSK) × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((Commands.lowQueries cfg rootIndex parsed (.inl (.inr (.serverSend keyId plaintext)))).run before)).run lower)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2 = (lower.2.2.1 + hits, lower.2.2.2) ∧
      result.1.2.1.1.server.world.world.produced.length ≤ before.1.1.server.world.world.produced.length + hits := by
  have adapter : simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter (.inl (.inr (.serverSend keyId plaintext)))) =
        (RegistrationNativeRawAdapter.TypedSpec.query (.inr (.serverSend keyId (TranscriptAuthParts.absSlice plaintext))) :
          OracleComp RegistrationNativeRawAdapter.TypedSpec (Option RawCtxSourceSend.Encrypted)) := by
    change simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativeInterface.Spec.query (.inr (.serverSend keyId (TranscriptAuthParts.absSlice plaintext)))) = _
    rw [_root_.simulateQ_spec_query]
    rfl
  simp only [Commands.lowQueries, StateT.run] at reached
  rw [adapter] at reached
  simp only [simulateQ_map, map_apply, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  let exposed := RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
    (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept
      (.inl (.inl (parsed, .inl (.inr (.serverSend keyId plaintext)))))
  have fixed : actual ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((simulateQ (Commands.typedQueries cfg rootIndex exposed)
          (RegistrationNativeRawAdapter.TypedSpec.query (.inr (.serverSend keyId (TranscriptAuthParts.absSlice plaintext))) :
            OracleComp RegistrationNativeRawAdapter.TypedSpec (Option RawCtxSourceSend.Encrypted))).run ([], before))).run lower) := called
  rw [_root_.simulateQ_spec_query] at fixed
  exact typed_server_counts cfg world stop direction position implementation rootIndex exposed (TranscriptAuthParts.absSlice plaintext) keyId
    ([], before) selected lower actual fixed

/-- The actual refused Server low send preserves its full reply, ordered observations and selected-send bill. -/
theorem low_server_refused_counts
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (rootIndex parsed : Nat) (keyId : U64) (plaintext : Pqxdh.Bytes) (oversized : ¬ plaintext.length ≤ Usize.max) (before : State n source P KemSK)
    (selected : ∀ entry, kernel (.serverPeer keyId) before.1.1 = some entry →
      entry.send_chain = (direction, .lineage position))
    (lower : Nat × (R × Counts))
    (result : ((Option RawCtxSourceSend.Encrypted × List (Option CellService.Handle)) × State n source P KemSK) × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((Commands.lowQueries cfg rootIndex parsed (.inr (.serverSend keyId plaintext oversized))).run before)).run lower)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2 = (lower.2.2.1 + hits, lower.2.2.2) ∧
      result.1.2.1.1.server.world.world.produced.length ≤ before.1.1.server.world.world.produced.length + hits := by
  have adapter : simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter (.inr (.serverSend keyId plaintext oversized))) =
        (RegistrationNativeRawAdapter.TypedSpec.query (.inr (.serverSend keyId (plaintext))) :
          OracleComp RegistrationNativeRawAdapter.TypedSpec (Option RawCtxSourceSend.Encrypted)) := by
    change simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativeInterface.Spec.query (.inr (.serverSend keyId (plaintext)))) = _
    rw [_root_.simulateQ_spec_query]
    rfl
  simp only [Commands.lowQueries, StateT.run] at reached
  rw [adapter] at reached
  simp only [simulateQ_spec_query, simulateQ_map, map_apply, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact typed_server_counts cfg world stop direction position implementation rootIndex _ (plaintext) keyId
    ([], before) selected lower actual called

/-- The actual public Beacon low send preserves its full reply, ordered observations and selected-send bill. -/
theorem low_beacon_public_counts
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (rootIndex parsed : Nat) (owner : Nat) (plaintext : Slice U8) (before : State n source P KemSK)
    (selected : ∀ entry, kernel (.beacon owner) before.1.1 = some entry →
      entry.send_chain = (direction, .lineage position))
    (lower : Nat × (R × Counts))
    (result : ((Option RawCtxSourceSend.Encrypted × List (Option CellService.Handle)) × State n source P KemSK) × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((Commands.lowQueries cfg rootIndex parsed (.inl (.inr (.beaconSend owner plaintext)))).run before)).run lower)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2 = (lower.2.2.1 + hits, lower.2.2.2) ∧
      result.1.2.1.1.server.world.world.produced.length ≤ before.1.1.server.world.world.produced.length + hits := by
  have adapter : simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter (.inl (.inr (.beaconSend owner plaintext)))) =
        (RegistrationNativeRawAdapter.TypedSpec.query (.inr (.beaconSend owner (TranscriptAuthParts.absSlice plaintext))) :
          OracleComp RegistrationNativeRawAdapter.TypedSpec (Option RawCtxSourceSend.Encrypted)) := by
    change simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativeInterface.Spec.query (.inr (.beaconSend owner (TranscriptAuthParts.absSlice plaintext)))) = _
    rw [_root_.simulateQ_spec_query]
    rfl
  simp only [Commands.lowQueries, StateT.run] at reached
  rw [adapter] at reached
  simp only [simulateQ_map, map_apply, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  let exposed := RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
    (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept
      (.inl (.inl (parsed, .inl (.inr (.beaconSend owner plaintext)))))
  have fixed : actual ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((simulateQ (Commands.typedQueries cfg rootIndex exposed)
          (RegistrationNativeRawAdapter.TypedSpec.query (.inr (.beaconSend owner (TranscriptAuthParts.absSlice plaintext))) :
            OracleComp RegistrationNativeRawAdapter.TypedSpec (Option RawCtxSourceSend.Encrypted))).run ([], before))).run lower) := called
  rw [_root_.simulateQ_spec_query] at fixed
  exact typed_beacon_counts cfg world stop direction position implementation rootIndex exposed owner (TranscriptAuthParts.absSlice plaintext)
    ([], before) selected lower actual fixed

/-- The actual refused Beacon low send preserves its full reply, ordered observations and selected-send bill. -/
theorem low_beacon_refused_counts
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (rootIndex parsed : Nat) (owner : Nat) (plaintext : Pqxdh.Bytes) (oversized : ¬ plaintext.length ≤ Usize.max) (before : State n source P KemSK)
    (selected : ∀ entry, kernel (.beacon owner) before.1.1 = some entry →
      entry.send_chain = (direction, .lineage position))
    (lower : Nat × (R × Counts))
    (result : ((Option RawCtxSourceSend.Encrypted × List (Option CellService.Handle)) × State n source P KemSK) × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((Commands.lowQueries cfg rootIndex parsed (.inr (.beaconSend owner plaintext oversized))).run before)).run lower)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2 = (lower.2.2.1 + hits, lower.2.2.2) ∧
      result.1.2.1.1.server.world.world.produced.length ≤ before.1.1.server.world.world.produced.length + hits := by
  have adapter : simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter (.inr (.beaconSend owner plaintext oversized))) =
        (RegistrationNativeRawAdapter.TypedSpec.query (.inr (.beaconSend owner (plaintext))) :
          OracleComp RegistrationNativeRawAdapter.TypedSpec (Option RawCtxSourceSend.Encrypted)) := by
    change simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativeInterface.Spec.query (.inr (.beaconSend owner (plaintext)))) = _
    rw [_root_.simulateQ_spec_query]
    rfl
  simp only [Commands.lowQueries, StateT.run] at reached
  rw [adapter] at reached
  simp only [simulateQ_spec_query, simulateQ_map, map_apply, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact typed_beacon_counts cfg world stop direction position implementation rootIndex _ owner (plaintext)
    ([], before) selected lower actual called

omit primitive in
/-- The actual public or trusted-refused send constructor determines its original native owner. -/
def lowSendOwner : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain →
    Option RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner
  | .inl (.inr (.serverSend keyId _)) | .inr (.serverSend keyId _ _) => some (.serverPeer keyId)
  | .inl (.inr (.beaconSend owner _)) | .inr (.beaconSend owner _ _) => some (.beacon owner)
  | _ => none

/-- Every actual low send constructor inherits the same accounting from its internally selected native owner. -/
theorem low_counts
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (rootIndex parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner)
    (sends : lowSendOwner query = some owner) (before : State n source P KemSK)
    (selected : ∀ entry, kernel owner before.1.1 = some entry →
      entry.send_chain = (direction, .lineage position))
    (lower : Nat × (R × Counts))
    (result : ((RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option CellService.Handle)) × State n source P KemSK) × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((Commands.lowQueries cfg rootIndex parsed query).run before)).run lower)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2 = (lower.2.2.1 + hits, lower.2.2.2) ∧
      result.1.2.1.1.server.world.world.produced.length ≤ before.1.1.server.world.world.produced.length + hits := by
  cases query with
  | inl query =>
      cases query with
      | inl coin => cases sends
      | inr command =>
          cases command with
          | serverSend keyId plaintext =>
              cases sends
              exact low_server_public_counts cfg world stop direction position implementation rootIndex parsed
                keyId plaintext before selected lower result reached
          | beaconSend index plaintext =>
              cases sends
              exact low_beacon_public_counts cfg world stop direction position implementation rootIndex parsed
                index plaintext before selected lower result reached
          | _ => cases sends
  | inr refused =>
      cases refused with
      | serverSend keyId plaintext oversized =>
          cases sends
          exact low_server_refused_counts cfg world stop direction position implementation rootIndex parsed
            keyId plaintext oversized before selected lower result reached
      | beaconSend index plaintext oversized =>
          cases sends
          exact low_beacon_refused_counts cfg world stop direction position implementation rootIndex parsed
            index plaintext oversized before selected lower result reached

omit primitive in
/-- Whole-run root/kernel coherence and the actual pre-query depth derive the selected sending coordinate internally. -/
theorem selected_chain
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (before : Native n source P) (scope : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (held : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent client before)
    (rootAt : (client.roots (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner scope.handle)).map
      (fun info => info.root) = some .root)
    (directionAt : RegistrationNativePlatformPublicAdapterLiveFsWitness.direction scope.handle = direction)
    (depthAt : (view before).depth scope = some position) :
    ∀ entry, kernel (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner scope.handle) before = some entry →
      entry.send_chain = (direction, .lineage position) := by
  cases found : client.roots (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner scope.handle) with
  | none => simp only [found, Option.map_none, reduceCtorEq] at rootAt
  | some info =>
      simp only [found, Option.map_some, Option.some.injEq] at rootAt
      obtain ⟨current, currentAt, aligned⟩ := held _ info found rootAt
      intro entry entryAt
      have same : current = entry := Option.some.inj (currentAt.symm.trans entryAt)
      subst current
      have ordinal : entry.control.send_sequence.val = position := by
        simpa only [view, entryAt, Option.map_some, Option.some.injEq] using depthAt
      rw [RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.KernelAt,
        RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.owner_direction, directionAt, ordinal] at aligned
      exact aligned

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.server_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.server_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.server_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.guarded_server_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.beacon_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.beacon_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.beacon_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSend.guarded_beacon_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.typed_server_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.typed_server_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.typed_server_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.server_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.typed_beacon_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.typed_beacon_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.typed_beacon_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.beacon_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.low_server_public_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.low_server_public_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.low_server_public_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.typed_server_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.low_server_refused_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.low_server_refused_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.low_server_refused_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.typed_server_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.low_beacon_public_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.low_beacon_public_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.low_beacon_public_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.typed_beacon_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.low_beacon_refused_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.low_beacon_refused_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.low_beacon_refused_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.typed_beacon_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.lowSendOwner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.lowSendOwner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.low_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.low_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.low_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.low_server_public_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.selected_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.selected_chain

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting.selected_chain includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.owner_direction]
