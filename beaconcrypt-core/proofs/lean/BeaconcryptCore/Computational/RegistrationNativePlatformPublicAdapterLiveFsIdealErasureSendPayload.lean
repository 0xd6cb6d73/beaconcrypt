-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordPayload
/-! Masked payload congruence through the actual owner and outer record publications. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata PeerMetadata : Type}
variable {I : Type} {base : OracleSpec I}

/-- Execute the actual service work and mask its complete projected stamped result. -/
noncomputable def maskedServiceRun {A K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (work : OracleComp ServiceSpec A)
    (next : Nat) (counter : C) (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :=
  maskStampedOutcome <$>
    (Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      ((simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position) work)).run (next, (counter, false), before)))

/-- The erased interpreter carries the same query-local mask and the entire projected result. -/
noncomputable def maskedErasedRun {A K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (work : OracleComp (ErasedKnownSpec K) A) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReplayView K) :=
  maskStampedOutcome <$>
    ((simulateQ (erasedStampedKnownReduction keep (pairKnownSeen stamp) decode crypto) work).run
      (next, (counter, false), before))

/-- A refused or absent pure branch retains the whole initial state and has no known-key mask event. -/
theorem masked_erased_run_pure {A K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (value : A) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReplayView K) :
    maskedErasedRun keep stamp decode crypto (pure value) next counter before =
      pure (some (value, (next, (counter, false), before))) := by
  simp only [maskedErasedRun, simulateQ_pure, StateT.run_pure, map_pure, maskStampedOutcome,
    maskKnownSeen, Bool.false_eq_true, ite_eq_right, not_false_eq_true]

/-- The mask's visible failure bit is exactly the original query-local known-key observation. -/
theorem masked_erased_failure_event {A K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (work : OracleComp (ErasedKnownSpec K) A) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReplayView K) :
    Option.isNone <$> maskedErasedRun keep stamp decode crypto work next counter before =
      (fun result => result.2.2.1.2) <$>
        ((simulateQ (erasedStampedKnownReduction keep (pairKnownSeen stamp) decode crypto) work).run
          (next, (counter, false), before)) := by
  simp only [maskedErasedRun, Functor.map_map, maskStampedOutcome, maskKnownSeen_isNone]

/-- A deterministic publication maps the same complete masked outcome. -/
theorem masked_service_run_map {A B K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (f : A → B) (work : OracleComp ServiceSpec A)
    (next : Nat) (counter : C) (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRun keep stamp decode crypto kdf world stop direction position (f <$> work) next counter before =
      Option.map (Prod.map f id) <$> maskedServiceRun keep stamp decode crypto kdf world stop direction position
        work next counter before := by
  simp only [maskedServiceRun, simulateQ_map, StateT.run_map, Functor.map_map,
    maskStampedOutcome, maskKnownSeen_map, Prod.map, id_eq]

/-- Erased publication retains the same mask event, stamp and replay state. -/
theorem masked_erased_run_map {A B K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (f : A → B) (work : OracleComp (ErasedKnownSpec K) A) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReplayView K) :
    maskedErasedRun keep stamp decode crypto (f <$> work) next counter before =
      Option.map (Prod.map f id) <$> maskedErasedRun keep stamp decode crypto work next counter before := by
  simp only [maskedErasedRun, simulateQ_map, StateT.run_map, Functor.map_map,
    maskStampedOutcome, maskKnownSeen_map, Prod.map, id_eq]

/-- The retained service law supplies the actual erased mask transport without a caller restriction at the final send. -/
theorem masked_service_erased {A K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (work : OracleComp ServiceSpec A) (safe : work.AllQueriesSatisfy RetainedServiceQuery)
    (next : Nat) (counter : C) (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRun keep stamp decode crypto kdf world stop direction position work next counter before =
      maskedErasedRun keep stamp decode crypto
        (simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position) work))
        next counter (before.1, receiveView keep before.2) := by
  unfold maskedServiceRun maskedErasedRun
  rw [retained_stamped_known_program_view keep fits (pairKnownSeen stamp) (pairKnownSeen_class stamp respects)
    decode crypto _ (finish_evaluate_retained kdf world stop direction position work safe)]
  rfl

/-- The original empty guard and exact reached-owner publication preserve the send payload law. -/
theorem record_send_owner_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (sender : U64)
    (owner : Records.RecordOwner Metadata) (left right : Pqxdh.Bytes) (same : keep left = keep right)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRun keep stamp decode crypto kdf world stop direction position
      (erasedRecordSendOwner (source := source) reserve sender left owner past beforeWord) next counter before =ᵈ
    maskedServiceRun keep stamp decode crypto kdf world stop direction position
      (erasedRecordSendOwner (source := source) reserve sender right owner past beforeWord) next counter before := by
  have lengths := fits_length fits same
  have empty : left.isEmpty = right.isEmpty := by
    cases left <;> cases right <;> simp_all
  by_cases absent : left.isEmpty
  · simp only [erasedRecordSendOwner, ← empty, ite_eq_left absent]
    exact EvalDistEq.refl _
  · simp only [erasedRecordSendOwner, ← empty, ite_eq_right absent]
    rw [masked_service_run_map, masked_service_run_map]
    exact (record_send_payload_masked keep stamp respects kdf world stop direction position fits
      decode RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto reserve owner.kernel
      ⟨left, owner.expectedSender, sender, owner.associatedData⟩ left right same past beforeWord next counter before).map _

/-- Actual send queries derive their retained-query condition internally on the same owner execution. -/
theorem record_owner_query_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : U64) (frameDecode : RawCtxReceive.FrameDecoder) (owner : Records.RecordOwner Metadata)
    (left right : Pqxdh.Bytes) (same : keep left = keep right)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedErasedRun keep stamp decode crypto
      (erasedRecordOwnerQuery (source := source) keep kdf world stop direction position reserve sender frameDecode
        (.inl left) owner past beforeWord) next counter (before.1, receiveView keep before.2) =ᵈ
    maskedErasedRun keep stamp decode crypto
      (erasedRecordOwnerQuery (source := source) keep kdf world stop direction position reserve sender frameDecode
        (.inl right) owner past beforeWord) next counter (before.1, receiveView keep before.2) := by
  change maskedErasedRun keep stamp decode crypto
      (simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
        (erasedRecordSendOwner (source := source) reserve sender left owner past beforeWord)))
      next counter (before.1, receiveView keep before.2) =ᵈ
    maskedErasedRun keep stamp decode crypto
      (simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
        (erasedRecordSendOwner (source := source) reserve sender right owner past beforeWord)))
      next counter (before.1, receiveView keep before.2)
  rw [← masked_service_erased keep stamp respects decode crypto kdf world stop direction position fits _
      (erased_record_send_owner_queries reserve sender left owner past beforeWord) next counter before,
    ← masked_service_erased keep stamp respects decode crypto kdf world stop direction position fits _
      (erased_record_send_owner_queries reserve sender right owner past beforeWord) next counter before]
  exact record_send_owner_payload_masked keep stamp respects decode crypto kdf world stop direction position fits
    reserve sender owner left right same past beforeWord next counter before

/-- The actual Server peer lookup and exact returned-kernel publication preserve the masked payload law. -/
theorem record_server_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (keyId : U64) (state : Records.RecordServer Metadata PeerMetadata)
    (left right : Pqxdh.Bytes) (same : keep left = keep right)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedErasedRun keep stamp decode crypto
      (erasedRecordServerQuery (source := source) keep kdf world stop direction position reserve associatedData sender
        route frameDecode (.inl (left, keyId)) state past beforeWord) next counter (before.1, receiveView keep before.2) =ᵈ
    maskedErasedRun keep stamp decode crypto
      (erasedRecordServerQuery (source := source) keep kdf world stop direction position reserve associatedData sender
        route frameDecode (.inl (right, keyId)) state past beforeWord) next counter (before.1, receiveView keep before.2) := by
  let work (plaintext : Pqxdh.Bytes) : OracleComp (ErasedKnownSpec K)
      (((Option RawCtxSourceSend.Encrypted × Records.RecordServer Metadata PeerMetadata) ×
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) × SlotViewType n source P KemSK) :=
    match (fun peer => (keyId, peer)) <$> state.server.peers keyId with
    | none => pure (((none, state), past), beforeWord)
    | some (selectedKey, peer) => (fun result => ((recordServerPublish state selectedKey peer result.1.1, result.1.2), result.2)) <$>
        erasedRecordOwnerQuery (source := source) keep kdf world stop direction position reserve
          (sender state.server.metadata) (fun _ => none) (.inl plaintext)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
            associatedData selectedKey peer state.rawAttempts) past beforeWord
  change maskedErasedRun keep stamp decode crypto (work left) next counter (before.1, receiveView keep before.2) =ᵈ
    maskedErasedRun keep stamp decode crypto (work right) next counter (before.1, receiveView keep before.2)
  cases selected : state.server.peers keyId with
  | none =>
      simp only [work, selected, Option.map_eq_map, Option.map_none]
      exact EvalDistEq.refl _
  | some peer =>
      simp only [work, selected, Option.map_eq_map, Option.map_some]
      rw [masked_erased_run_map, masked_erased_run_map]
      exact (record_owner_query_payload_masked keep stamp respects decode crypto kdf world stop direction position fits
        reserve (sender state.server.metadata) (fun _ => none)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected
          associatedData keyId peer state.rawAttempts) left right same past beforeWord next counter before).map _

/-- Inactive and established Beacon phases preserve the same masked full-result law and original shell. -/
theorem record_beacon_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frameDecode : RawCtxReceive.FrameDecoder) (beacon : Records.RecordBeacon)
    (left right : Pqxdh.Bytes) (same : keep left = keep right)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedErasedRun keep stamp decode crypto
      (erasedRecordBeaconQuery (source := source) keep kdf world stop direction position reserve frameDecode
        (.inl left) beacon past beforeWord) next counter (before.1, receiveView keep before.2) =ᵈ
    maskedErasedRun keep stamp decode crypto
      (erasedRecordBeaconQuery (source := source) keep kdf world stop direction position reserve frameDecode
        (.inl right) beacon past beforeWord) next counter (before.1, receiveView keep before.2) := by
  let work (plaintext : Pqxdh.Bytes) : OracleComp (ErasedKnownSpec K)
      (((Option RawCtxSourceSend.Encrypted × Records.RecordBeacon) ×
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) × SlotViewType n source P KemSK) :=
    match beacon with
    | (.inactive phase, attempts) => pure (((none, (.inactive phase, attempts)), past), beforeWord)
    | (.established shell kernel, attempts) =>
      (fun result => (((result.1.1.1,
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase.established shell result.1.1.2.kernel,
          result.1.1.2.rawAttempts)), result.1.2), result.2)) <$>
        erasedRecordOwnerQuery (source := source) keep kdf world stop direction position reserve shell.identityKeyId
          frameDecode (.inl plaintext) (recordBeaconSelected shell kernel attempts) past beforeWord
  change maskedErasedRun keep stamp decode crypto (work left) next counter (before.1, receiveView keep before.2) =ᵈ
    maskedErasedRun keep stamp decode crypto (work right) next counter (before.1, receiveView keep before.2)
  rcases beacon with ⟨phase, attempts⟩
  cases phase with
  | inactive phase =>
      dsimp only [work]
      exact EvalDistEq.refl _
  | established shell kernel =>
      dsimp only [work]
      rw [masked_erased_run_map, masked_erased_run_map]
      exact (record_owner_query_payload_masked keep stamp respects decode crypto kdf world stop direction position fits
        reserve shell.identityKeyId frameDecode (recordBeaconSelected shell kernel attempts)
        left right same past beforeWord next counter before).map _

/-- Actual optional Server storage is selected internally and published over the same reached state. -/
theorem record_physical_server_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder) (keyId : U64)
    (left right : Pqxdh.Bytes) (same : keep left = keep right)
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedErasedRun keep stamp decode crypto
      (erasedRecordPhysicalServer (source := source) keep kdf world stop direction position reserve route frameDecode
        (.inl (left, keyId)) beforeWord) next counter (before.1, receiveView keep before.2) =ᵈ
    maskedErasedRun keep stamp decode crypto
      (erasedRecordPhysicalServer (source := source) keep kdf world stop direction position reserve route frameDecode
        (.inl (right, keyId)) beforeWord) next counter (before.1, receiveView keep before.2) := by
  let work (plaintext : Pqxdh.Bytes) : OracleComp (ErasedKnownSpec K)
      (Option RawCtxSourceSend.Encrypted × SlotViewType n source P KemSK) :=
    match beforeWord.1.1.1.world.world.server with
    | none => pure (none, beforeWord)
    | some server => (fun result => (result.1.1.1,
        publishViewedServerRecord (source := source) server.sender result.1.1.2
          (PqxdhDeploymentNative.serverTag (.inl (plaintext, keyId))) result.1.2 result.2)) <$>
        erasedRecordServerQuery (source := source) keep kdf world stop direction position reserve
          PqxdhRefinement.absBytes (fun _ => server.sender) route frameDecode (.inl (plaintext, keyId)) server.records [] beforeWord
  change maskedErasedRun keep stamp decode crypto (work left) next counter (before.1, receiveView keep before.2) =ᵈ
    maskedErasedRun keep stamp decode crypto (work right) next counter (before.1, receiveView keep before.2)
  cases selected : beforeWord.1.1.1.world.world.server with
  | none =>
      simp only [work, selected]
      exact EvalDistEq.refl _
  | some server =>
      simp only [work, selected]
      rw [masked_erased_run_map, masked_erased_run_map]
      exact (record_server_payload_masked keep stamp respects decode crypto kdf world stop direction position fits
        reserve PqxdhRefinement.absBytes (fun _ => server.sender) route frameDecode keyId server.records
        left right same [] beforeWord next counter before).map _

/-- Actual Beacon admission and complete frame publication preserve the send payload law without a selected-owner certificate. -/
theorem record_physical_beacon_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frameDecode : RawCtxReceive.FrameDecoder) (owner : Nat)
    (left right : Pqxdh.Bytes) (same : keep left = keep right)
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedErasedRun keep stamp decode crypto
      (erasedRecordPhysicalBeacon (source := source) keep kdf world stop direction position reserve frameDecode owner
        (.inl left) beforeWord) next counter (before.1, receiveView keep before.2) =ᵈ
    maskedErasedRun keep stamp decode crypto
      (erasedRecordPhysicalBeacon (source := source) keep kdf world stop direction position reserve frameDecode owner
        (.inl right) beforeWord) next counter (before.1, receiveView keep before.2) := by
  let work (plaintext : Pqxdh.Bytes) : OracleComp (ErasedKnownSpec K)
      (Option RawCtxSourceSend.Encrypted × SlotViewType n source P KemSK) :=
    match (recordPhysicalOwners (source := source) beforeWord)[owner]? with
    | none => pure (none, beforeWord)
    | some phase => (fun result => (result.1.1.1,
        publishViewedBeaconRecord (source := source) owner result.1.1.2 result.1.2 result.2)) <$>
        erasedRecordBeaconQuery (source := source) keep kdf world stop direction position reserve frameDecode
          (.inl plaintext) (phase, beforeWord.1.1.1.world.world.ownerRaw owner) [] beforeWord
  change maskedErasedRun keep stamp decode crypto (work left) next counter (before.1, receiveView keep before.2) =ᵈ
    maskedErasedRun keep stamp decode crypto (work right) next counter (before.1, receiveView keep before.2)
  cases selected : (recordPhysicalOwners (source := source) beforeWord)[owner]? with
  | none =>
      simp only [work, selected]
      exact EvalDistEq.refl _
  | some phase =>
      simp only [work, selected]
      rw [masked_erased_run_map, masked_erased_run_map]
      exact (record_beacon_payload_masked keep stamp respects decode crypto kdf world stop direction position fits
        reserve frameDecode (phase, beforeWord.1.1.1.world.world.ownerRaw owner)
        left right same [] beforeWord next counter before).map _

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskedServiceRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskedServiceRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskedErasedRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskedErasedRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_erased_run_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_erased_run_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_erased_failure_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_erased_failure_event

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_run_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_run_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_erased_run_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_erased_run_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_erased' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_erased

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_payload_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_query_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_query_payload_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_server_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_server_payload_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_payload_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_server_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_server_payload_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_beacon_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_beacon_payload_masked

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_erased_failure_event includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskKnownSeen_isNone]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_run_map includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskKnownSeen_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_erased_run_map includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskKnownSeen_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_erased includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_stamped_known_program_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_evaluate_retained]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_payload_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_payload_masked,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fits_length]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_query_payload_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_payload_masked,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_erased]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_server_payload_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_query_payload_masked]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_payload_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_query_payload_masked]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_server_payload_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_server_payload_masked]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_beacon_payload_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_payload_masked]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
