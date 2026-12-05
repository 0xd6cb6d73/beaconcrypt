-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRawMapped
/-! Complete original raw adapter dispatch through both compilers, with all concrete branch compatibility discharged internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}
variable {I : Type} {base : OracleSpec I}

theorem raw_all_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (wire : RegistrationNativeWire.Wire) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (query : RegistrationNativeInterface.Spec.Domain) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map
      (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        query)
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
            (RegistrationNativeRawAdapter.adapter wire query)) before))).run (next, replay) =
      erasedRawTypedWork keep (erasedKnownReduction keep decode crypto) wire cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, receiveView keep replay.2) query := by
  cases query with
  | inl coin =>
      let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inl coin)
      let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inl coin)
      have adapterStep : (simulateQ (Commands.typedQueries cfg rootIndex exposed)
          (RegistrationNativeRawAdapter.adapter wire nativeQuery)).run before =
          (Commands.typedQueries cfg rootIndex exposed typedQuery).run before := by
        change (simulateQ (Commands.typedQueries cfg rootIndex exposed)
          (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _)).run before = _
        rw [simulateQ_spec_query]
      change Prod.map (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before typedQuery)
        (Prod.map id (Prod.map id (receiveView keep))) <$>
        (simulateQ (randomKnownReduction decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position)
            (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = erasedTypedWork keep (erasedKnownReduction keep decode crypto) cfg rootIndex exposed world stop direction position (observedSlotView direction position before) (next, replay.1, receiveView keep replay.2) typedQuery
      rw [adapterStep]
      exact typed_all_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop typedQuery before next replay
  | inr command =>
      cases command with
      | create edRaw mlRaw keyId =>
          cases edStep : PqxdhDeploymentInterface.parsePin edRaw with
          | none =>
              let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.create edRaw mlRaw keyId))
              let refused : RegistrationNativeInterface.Spec.Range nativeQuery := none
              have adapterStep : RegistrationNativeRawAdapter.adapter wire nativeQuery =
                  (pure refused : OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
                simp only [nativeQuery, RegistrationNativeRawAdapter.adapter, edStep]
                rfl
              change Prod.map (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before nativeQuery)
                (Prod.map id (Prod.map id (receiveView keep))) <$>
                (simulateQ (randomKnownReduction decode crypto)
                  (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                    (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                      (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = _
              rw [adapterStep, simulateQ_pure, StateT.run_pure, raw_service_pure, LawfulMonad.map_pure']
              simp only [nativeQuery, refused, rawTypedResultView, erasedRawTypedWork, edStep, Prod.map]
              rfl
          | some edPin =>
              cases mlStep : RegistrationNativeWire.parseMldsaPin mlRaw with
              | none =>
                  let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.create edRaw mlRaw keyId))
                  let refused : RegistrationNativeInterface.Spec.Range nativeQuery := none
                  have adapterStep : RegistrationNativeRawAdapter.adapter wire nativeQuery =
                      (pure refused : OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
                    simp only [nativeQuery, RegistrationNativeRawAdapter.adapter, edStep, mlStep]
                    rfl
                  change Prod.map (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before nativeQuery)
                    (Prod.map id (Prod.map id (receiveView keep))) <$>
                    (simulateQ (randomKnownReduction decode crypto)
                      (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                        (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                          (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = _
                  rw [adapterStep, simulateQ_pure, StateT.run_pure, raw_service_pure, LawfulMonad.map_pure']
                  simp only [nativeQuery, refused, rawTypedResultView, erasedRawTypedWork, edStep, mlStep, Prod.map]
                  rfl
              | some mlPin =>
                  let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.create edRaw mlRaw keyId))
                  let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.create edPin mlPin keyId))
                  let post : RegistrationNativeRawAdapter.TypedSpec.Range typedQuery → RegistrationNativeInterface.Spec.Range nativeQuery :=
                    RegistrationNativeRawAdapter.resultOption
                  let erasedPost :
                      TypedReplyAt Kept
                        (typedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
                          (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead typedQuery (slotView direction position before.2)) typedQuery →
                      RawTypedReplyAt Kept
                        (rawTypedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
                          (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead nativeQuery (slotView direction position before.2)) nativeQuery :=
                    RegistrationNativeRawAdapter.resultOption
                  have adapterStep : RegistrationNativeRawAdapter.adapter wire nativeQuery =
                      post <$> (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
                    simp only [nativeQuery, typedQuery, RegistrationNativeRawAdapter.adapter, edStep, mlStep]
                    rfl
                  have joined := raw_mapped_compiled keep cfg rootIndex exposed direction position fits wire decode crypto world stop
                    nativeQuery typedQuery before next replay post erasedPost (fun _ _ => rfl)
                  change Prod.map (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before nativeQuery)
                    (Prod.map id (Prod.map id (receiveView keep))) <$>
                    (simulateQ (randomKnownReduction decode crypto)
                      (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                        (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                          (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = _
                  rw [adapterStep]
                  simp only [nativeQuery, erasedRawTypedWork, edStep, mlStep]
                  exact joined
      | bundle owner =>
          let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.bundle owner))
          let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.bundle owner))
          let post : RegistrationNativeRawAdapter.TypedSpec.Range typedQuery → RegistrationNativeInterface.Spec.Range nativeQuery :=
            RegistrationNativeRawAdapter.resultOption
          let erasedPost :
              TypedReplyAt Kept
                (typedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
                  (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead typedQuery (slotView direction position before.2)) typedQuery →
              RawTypedReplyAt Kept
                (rawTypedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
                  (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead nativeQuery (slotView direction position before.2)) nativeQuery :=
            RegistrationNativeRawAdapter.resultOption
          have adapterStep : RegistrationNativeRawAdapter.adapter wire nativeQuery =
              post <$> (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
            rfl
          have joined := raw_mapped_compiled keep cfg rootIndex exposed direction position fits wire decode crypto world stop
            nativeQuery typedQuery before next replay post erasedPost (fun _ _ => rfl)
          change Prod.map (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before nativeQuery)
            (Prod.map id (Prod.map id (receiveView keep))) <$>
            (simulateQ (randomKnownReduction decode crypto)
              (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                  (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = _
          rw [adapterStep]
          exact joined
      | accept raw =>
          cases packetStep : RegistrationNativeWire.readInit wire raw with
          | none =>
              let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.accept raw))
              let refused : RegistrationNativeInterface.Spec.Range nativeQuery := none
              have adapterStep : RegistrationNativeRawAdapter.adapter wire nativeQuery =
                  (pure refused : OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
                simp only [nativeQuery, RegistrationNativeRawAdapter.adapter, packetStep]
                rfl
              change Prod.map (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before nativeQuery)
                (Prod.map id (Prod.map id (receiveView keep))) <$>
                (simulateQ (randomKnownReduction decode crypto)
                  (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                    (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                      (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = _
              rw [adapterStep, simulateQ_pure, StateT.run_pure, raw_service_pure, LawfulMonad.map_pure']
              simp only [nativeQuery, refused, rawTypedResultView, erasedRawTypedWork, packetStep, Prod.map]
              rfl
          | some packet =>
              let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.accept raw))
              let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.accept packet))
              let post : RegistrationNativeRawAdapter.TypedSpec.Range typedQuery → RegistrationNativeInterface.Spec.Range nativeQuery :=
                RegistrationNativeRawAdapter.resultOption
              let erasedPost :
                  TypedReplyAt Kept
                    (typedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
                      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead typedQuery (slotView direction position before.2)) typedQuery →
                  RawTypedReplyAt Kept
                    (rawTypedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
                      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead nativeQuery (slotView direction position before.2)) nativeQuery :=
                RegistrationNativeRawAdapter.resultOption
              have adapterStep : RegistrationNativeRawAdapter.adapter wire nativeQuery =
                  post <$> (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
                simp only [nativeQuery, typedQuery, RegistrationNativeRawAdapter.adapter, packetStep]
                rfl
              have joined := raw_mapped_compiled keep cfg rootIndex exposed direction position fits wire decode crypto world stop
                nativeQuery typedQuery before next replay post erasedPost (fun _ _ => rfl)
              change Prod.map (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before nativeQuery)
                (Prod.map id (Prod.map id (receiveView keep))) <$>
                (simulateQ (randomKnownReduction decode crypto)
                  (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                    (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                      (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = _
              rw [adapterStep]
              simp only [nativeQuery, erasedRawTypedWork, packetStep]
              exact joined
      | build handle payload =>
          let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.build handle payload))
          let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.build handle (RegistrationNativeRawAdapter.application payload)))
          let post : RegistrationNativeRawAdapter.TypedSpec.Range typedQuery → RegistrationNativeInterface.Spec.Range nativeQuery :=
            RegistrationNativeRawAdapter.responseOption
          let erasedPost :
              TypedReplyAt Kept
                (typedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
                  (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead typedQuery (slotView direction position before.2)) typedQuery →
              RawTypedReplyAt Kept
                (rawTypedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
                  (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead nativeQuery (slotView direction position before.2)) nativeQuery :=
            RegistrationNativeRawAdapter.responseOption
          have adapterStep : RegistrationNativeRawAdapter.adapter wire nativeQuery =
              post <$> (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
            rfl
          have joined := raw_mapped_compiled keep cfg rootIndex exposed direction position fits wire decode crypto world stop
            nativeQuery typedQuery before next replay post erasedPost (fun _ _ => rfl)
          change Prod.map (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before nativeQuery)
            (Prod.map id (Prod.map id (receiveView keep))) <$>
            (simulateQ (randomKnownReduction decode crypto)
              (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                  (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = _
          rw [adapterStep]
          exact joined
      | finish owner raw =>
          exact raw_finish_compiled keep cfg rootIndex exposed direction position fits wire decode crypto world stop owner raw before next replay
      | hmac key message =>
          let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.hmac key message))
          let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.hmac key message))
          have adapterStep : (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.adapter wire nativeQuery)).run before =
              (Commands.typedQueries cfg rootIndex exposed typedQuery).run before := by
            change (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _)).run before = _
            rw [simulateQ_spec_query]
          change Prod.map (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before typedQuery)
            (Prod.map id (Prod.map id (receiveView keep))) <$>
            (simulateQ (randomKnownReduction decode crypto)
              (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                  (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = erasedTypedWork keep (erasedKnownReduction keep decode crypto) cfg rootIndex exposed world stop direction position (observedSlotView direction position before) (next, replay.1, receiveView keep replay.2) typedQuery
          rw [adapterStep]
          exact typed_all_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop typedQuery before next replay
      | hash bytes =>
          let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.hash bytes))
          let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.hash bytes))
          have adapterStep : (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.adapter wire nativeQuery)).run before =
              (Commands.typedQueries cfg rootIndex exposed typedQuery).run before := by
            change (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _)).run before = _
            rw [simulateQ_spec_query]
          change Prod.map (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before typedQuery)
            (Prod.map id (Prod.map id (receiveView keep))) <$>
            (simulateQ (randomKnownReduction decode crypto)
              (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                  (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = erasedTypedWork keep (erasedKnownReduction keep decode crypto) cfg rootIndex exposed world stop direction position (observedSlotView direction position before) (next, replay.1, receiveView keep replay.2) typedQuery
          rw [adapterStep]
          exact typed_all_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop typedQuery before next replay
      | serverSend key plaintext =>
          let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.serverSend key plaintext))
          let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.serverSend key plaintext))
          have adapterStep : (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.adapter wire nativeQuery)).run before =
              (Commands.typedQueries cfg rootIndex exposed typedQuery).run before := by
            change (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _)).run before = _
            rw [simulateQ_spec_query]
          change Prod.map (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before typedQuery)
            (Prod.map id (Prod.map id (receiveView keep))) <$>
            (simulateQ (randomKnownReduction decode crypto)
              (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                  (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = erasedTypedWork keep (erasedKnownReduction keep decode crypto) cfg rootIndex exposed world stop direction position (observedSlotView direction position before) (next, replay.1, receiveView keep replay.2) typedQuery
          rw [adapterStep]
          exact typed_all_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop typedQuery before next replay
      | serverRaw raw =>
          let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.serverRaw raw))
          let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.serverRaw raw))
          have adapterStep : (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.adapter wire nativeQuery)).run before =
              (Commands.typedQueries cfg rootIndex exposed typedQuery).run before := by
            change (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _)).run before = _
            rw [simulateQ_spec_query]
          change Prod.map (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before typedQuery)
            (Prod.map id (Prod.map id (receiveView keep))) <$>
            (simulateQ (randomKnownReduction decode crypto)
              (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                  (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = erasedTypedWork keep (erasedKnownReduction keep decode crypto) cfg rootIndex exposed world stop direction position (observedSlotView direction position before) (next, replay.1, receiveView keep replay.2) typedQuery
          rw [adapterStep]
          exact typed_all_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop typedQuery before next replay
      | beaconSend owner plaintext =>
          let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.beaconSend owner plaintext))
          let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.beaconSend owner plaintext))
          have adapterStep : (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.adapter wire nativeQuery)).run before =
              (Commands.typedQueries cfg rootIndex exposed typedQuery).run before := by
            change (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _)).run before = _
            rw [simulateQ_spec_query]
          change Prod.map (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before typedQuery)
            (Prod.map id (Prod.map id (receiveView keep))) <$>
            (simulateQ (randomKnownReduction decode crypto)
              (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                  (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = erasedTypedWork keep (erasedKnownReduction keep decode crypto) cfg rootIndex exposed world stop direction position (observedSlotView direction position before) (next, replay.1, receiveView keep replay.2) typedQuery
          rw [adapterStep]
          exact typed_all_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop typedQuery before next replay
      | beaconRaw owner raw =>
          let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.beaconRaw owner raw))
          let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.beaconRaw owner raw))
          have adapterStep : (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.adapter wire nativeQuery)).run before =
              (Commands.typedQueries cfg rootIndex exposed typedQuery).run before := by
            change (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _)).run before = _
            rw [simulateQ_spec_query]
          change Prod.map (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before typedQuery)
            (Prod.map id (Prod.map id (receiveView keep))) <$>
            (simulateQ (randomKnownReduction decode crypto)
              (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                  (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = erasedTypedWork keep (erasedKnownReduction keep decode crypto) cfg rootIndex exposed world stop direction position (observedSlotView direction position before) (next, replay.1, receiveView keep replay.2) typedQuery
          rw [adapterStep]
          exact typed_all_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop typedQuery before next replay

theorem raw_all_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (wire : RegistrationNativeWire.Wire) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (query : RegistrationNativeInterface.Spec.Domain) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map
      (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        query)
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
            (RegistrationNativeRawAdapter.adapter wire query)) before))).run (next, replay) =
      erasedRawTypedWork keep (erasedStampedKnownReduction keep stamp decode crypto) wire cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) query := by
  cases query with
  | inl coin =>
      let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inl coin)
      let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inl coin)
      have adapterStep : (simulateQ (Commands.typedQueries cfg rootIndex exposed)
          (RegistrationNativeRawAdapter.adapter wire nativeQuery)).run before =
          (Commands.typedQueries cfg rootIndex exposed typedQuery).run before := by
        change (simulateQ (Commands.typedQueries cfg rootIndex exposed)
          (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _)).run before = _
        rw [simulateQ_spec_query]
      change Prod.map (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before typedQuery)
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction stamp decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position)
            (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = erasedTypedWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex exposed world stop direction position (observedSlotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) typedQuery
      rw [adapterStep]
      exact typed_all_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop typedQuery before next replay
  | inr command =>
      cases command with
      | create edRaw mlRaw keyId =>
          cases edStep : PqxdhDeploymentInterface.parsePin edRaw with
          | none =>
              let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.create edRaw mlRaw keyId))
              let refused : RegistrationNativeInterface.Spec.Range nativeQuery := none
              have adapterStep : RegistrationNativeRawAdapter.adapter wire nativeQuery =
                  (pure refused : OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
                simp only [nativeQuery, RegistrationNativeRawAdapter.adapter, edStep]
                rfl
              change Prod.map (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before nativeQuery)
                (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
                (simulateQ (stampedKnownReduction stamp decode crypto)
                  (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                    (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                      (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = _
              rw [adapterStep, simulateQ_pure, StateT.run_pure, raw_service_pure_stamped, LawfulMonad.map_pure']
              simp only [nativeQuery, refused, rawTypedResultView, erasedRawTypedWork, edStep, Prod.map]
              rfl
          | some edPin =>
              cases mlStep : RegistrationNativeWire.parseMldsaPin mlRaw with
              | none =>
                  let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.create edRaw mlRaw keyId))
                  let refused : RegistrationNativeInterface.Spec.Range nativeQuery := none
                  have adapterStep : RegistrationNativeRawAdapter.adapter wire nativeQuery =
                      (pure refused : OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
                    simp only [nativeQuery, RegistrationNativeRawAdapter.adapter, edStep, mlStep]
                    rfl
                  change Prod.map (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before nativeQuery)
                    (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
                    (simulateQ (stampedKnownReduction stamp decode crypto)
                      (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                        (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                          (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = _
                  rw [adapterStep, simulateQ_pure, StateT.run_pure, raw_service_pure_stamped, LawfulMonad.map_pure']
                  simp only [nativeQuery, refused, rawTypedResultView, erasedRawTypedWork, edStep, mlStep, Prod.map]
                  rfl
              | some mlPin =>
                  let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.create edRaw mlRaw keyId))
                  let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.create edPin mlPin keyId))
                  let post : RegistrationNativeRawAdapter.TypedSpec.Range typedQuery → RegistrationNativeInterface.Spec.Range nativeQuery :=
                    RegistrationNativeRawAdapter.resultOption
                  let erasedPost :
                      TypedReplyAt Kept
                        (typedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
                          (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead typedQuery (slotView direction position before.2)) typedQuery →
                      RawTypedReplyAt Kept
                        (rawTypedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
                          (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead nativeQuery (slotView direction position before.2)) nativeQuery :=
                    RegistrationNativeRawAdapter.resultOption
                  have adapterStep : RegistrationNativeRawAdapter.adapter wire nativeQuery =
                      post <$> (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
                    simp only [nativeQuery, typedQuery, RegistrationNativeRawAdapter.adapter, edStep, mlStep]
                    rfl
                  have joined := raw_mapped_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits wire decode crypto world stop
                    nativeQuery typedQuery before next replay post erasedPost (fun _ _ => rfl)
                  change Prod.map (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before nativeQuery)
                    (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
                    (simulateQ (stampedKnownReduction stamp decode crypto)
                      (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                        (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                          (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = _
                  rw [adapterStep]
                  simp only [nativeQuery, erasedRawTypedWork, edStep, mlStep]
                  exact joined
      | bundle owner =>
          let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.bundle owner))
          let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.bundle owner))
          let post : RegistrationNativeRawAdapter.TypedSpec.Range typedQuery → RegistrationNativeInterface.Spec.Range nativeQuery :=
            RegistrationNativeRawAdapter.resultOption
          let erasedPost :
              TypedReplyAt Kept
                (typedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
                  (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead typedQuery (slotView direction position before.2)) typedQuery →
              RawTypedReplyAt Kept
                (rawTypedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
                  (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead nativeQuery (slotView direction position before.2)) nativeQuery :=
            RegistrationNativeRawAdapter.resultOption
          have adapterStep : RegistrationNativeRawAdapter.adapter wire nativeQuery =
              post <$> (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
            rfl
          have joined := raw_mapped_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits wire decode crypto world stop
            nativeQuery typedQuery before next replay post erasedPost (fun _ _ => rfl)
          change Prod.map (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before nativeQuery)
            (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
            (simulateQ (stampedKnownReduction stamp decode crypto)
              (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                  (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = _
          rw [adapterStep]
          exact joined
      | accept raw =>
          cases packetStep : RegistrationNativeWire.readInit wire raw with
          | none =>
              let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.accept raw))
              let refused : RegistrationNativeInterface.Spec.Range nativeQuery := none
              have adapterStep : RegistrationNativeRawAdapter.adapter wire nativeQuery =
                  (pure refused : OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
                simp only [nativeQuery, RegistrationNativeRawAdapter.adapter, packetStep]
                rfl
              change Prod.map (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before nativeQuery)
                (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
                (simulateQ (stampedKnownReduction stamp decode crypto)
                  (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                    (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                      (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = _
              rw [adapterStep, simulateQ_pure, StateT.run_pure, raw_service_pure_stamped, LawfulMonad.map_pure']
              simp only [nativeQuery, refused, rawTypedResultView, erasedRawTypedWork, packetStep, Prod.map]
              rfl
          | some packet =>
              let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.accept raw))
              let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.accept packet))
              let post : RegistrationNativeRawAdapter.TypedSpec.Range typedQuery → RegistrationNativeInterface.Spec.Range nativeQuery :=
                RegistrationNativeRawAdapter.resultOption
              let erasedPost :
                  TypedReplyAt Kept
                    (typedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
                      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead typedQuery (slotView direction position before.2)) typedQuery →
                  RawTypedReplyAt Kept
                    (rawTypedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
                      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead nativeQuery (slotView direction position before.2)) nativeQuery :=
                RegistrationNativeRawAdapter.resultOption
              have adapterStep : RegistrationNativeRawAdapter.adapter wire nativeQuery =
                  post <$> (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
                simp only [nativeQuery, typedQuery, RegistrationNativeRawAdapter.adapter, packetStep]
                rfl
              have joined := raw_mapped_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits wire decode crypto world stop
                nativeQuery typedQuery before next replay post erasedPost (fun _ _ => rfl)
              change Prod.map (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before nativeQuery)
                (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
                (simulateQ (stampedKnownReduction stamp decode crypto)
                  (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                    (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                      (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = _
              rw [adapterStep]
              simp only [nativeQuery, erasedRawTypedWork, packetStep]
              exact joined
      | build handle payload =>
          let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.build handle payload))
          let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.build handle (RegistrationNativeRawAdapter.application payload)))
          let post : RegistrationNativeRawAdapter.TypedSpec.Range typedQuery → RegistrationNativeInterface.Spec.Range nativeQuery :=
            RegistrationNativeRawAdapter.responseOption
          let erasedPost :
              TypedReplyAt Kept
                (typedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
                  (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead typedQuery (slotView direction position before.2)) typedQuery →
              RawTypedReplyAt Kept
                (rawTypedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
                  (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead nativeQuery (slotView direction position before.2)) nativeQuery :=
            RegistrationNativeRawAdapter.responseOption
          have adapterStep : RegistrationNativeRawAdapter.adapter wire nativeQuery =
              post <$> (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
            rfl
          have joined := raw_mapped_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits wire decode crypto world stop
            nativeQuery typedQuery before next replay post erasedPost (fun _ _ => rfl)
          change Prod.map (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before nativeQuery)
            (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
            (simulateQ (stampedKnownReduction stamp decode crypto)
              (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                  (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = _
          rw [adapterStep]
          exact joined
      | finish owner raw =>
          exact raw_finish_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits wire decode crypto world stop owner raw before next replay
      | hmac key message =>
          let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.hmac key message))
          let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.hmac key message))
          have adapterStep : (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.adapter wire nativeQuery)).run before =
              (Commands.typedQueries cfg rootIndex exposed typedQuery).run before := by
            change (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _)).run before = _
            rw [simulateQ_spec_query]
          change Prod.map (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before typedQuery)
            (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
            (simulateQ (stampedKnownReduction stamp decode crypto)
              (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                  (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = erasedTypedWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex exposed world stop direction position (observedSlotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) typedQuery
          rw [adapterStep]
          exact typed_all_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop typedQuery before next replay
      | hash bytes =>
          let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.hash bytes))
          let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.hash bytes))
          have adapterStep : (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.adapter wire nativeQuery)).run before =
              (Commands.typedQueries cfg rootIndex exposed typedQuery).run before := by
            change (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _)).run before = _
            rw [simulateQ_spec_query]
          change Prod.map (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before typedQuery)
            (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
            (simulateQ (stampedKnownReduction stamp decode crypto)
              (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                  (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = erasedTypedWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex exposed world stop direction position (observedSlotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) typedQuery
          rw [adapterStep]
          exact typed_all_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop typedQuery before next replay
      | serverSend key plaintext =>
          let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.serverSend key plaintext))
          let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.serverSend key plaintext))
          have adapterStep : (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.adapter wire nativeQuery)).run before =
              (Commands.typedQueries cfg rootIndex exposed typedQuery).run before := by
            change (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _)).run before = _
            rw [simulateQ_spec_query]
          change Prod.map (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before typedQuery)
            (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
            (simulateQ (stampedKnownReduction stamp decode crypto)
              (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                  (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = erasedTypedWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex exposed world stop direction position (observedSlotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) typedQuery
          rw [adapterStep]
          exact typed_all_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop typedQuery before next replay
      | serverRaw raw =>
          let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.serverRaw raw))
          let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.serverRaw raw))
          have adapterStep : (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.adapter wire nativeQuery)).run before =
              (Commands.typedQueries cfg rootIndex exposed typedQuery).run before := by
            change (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _)).run before = _
            rw [simulateQ_spec_query]
          change Prod.map (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before typedQuery)
            (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
            (simulateQ (stampedKnownReduction stamp decode crypto)
              (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                  (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = erasedTypedWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex exposed world stop direction position (observedSlotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) typedQuery
          rw [adapterStep]
          exact typed_all_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop typedQuery before next replay
      | beaconSend owner plaintext =>
          let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.beaconSend owner plaintext))
          let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.beaconSend owner plaintext))
          have adapterStep : (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.adapter wire nativeQuery)).run before =
              (Commands.typedQueries cfg rootIndex exposed typedQuery).run before := by
            change (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _)).run before = _
            rw [simulateQ_spec_query]
          change Prod.map (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before typedQuery)
            (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
            (simulateQ (stampedKnownReduction stamp decode crypto)
              (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                  (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = erasedTypedWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex exposed world stop direction position (observedSlotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) typedQuery
          rw [adapterStep]
          exact typed_all_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop typedQuery before next replay
      | beaconRaw owner raw =>
          let nativeQuery : RegistrationNativeInterface.Spec.Domain := (.inr (.beaconRaw owner raw))
          let typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain := (.inr (.beaconRaw owner raw))
          have adapterStep : (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.adapter wire nativeQuery)).run before =
              (Commands.typedQueries cfg rootIndex exposed typedQuery).run before := by
            change (simulateQ (Commands.typedQueries cfg rootIndex exposed)
              (RegistrationNativeRawAdapter.TypedSpec.query typedQuery : OracleComp RegistrationNativeRawAdapter.TypedSpec _)).run before = _
            rw [simulateQ_spec_query]
          change Prod.map (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before typedQuery)
            (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
            (simulateQ (stampedKnownReduction stamp decode crypto)
              (simulateQ (evaluateCells cfg.setup.source world stop direction position)
                (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
                  (RegistrationNativeRawAdapter.adapter wire nativeQuery)) before))).run (next, replay) = erasedTypedWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex exposed world stop direction position (observedSlotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) typedQuery
          rw [adapterStep]
          exact typed_all_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop typedQuery before next replay

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_all_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_all_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_all_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_all_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_all_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_all_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_mapped_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_finish_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_service_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_all_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_all_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_mapped_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_finish_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_service_pure_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
