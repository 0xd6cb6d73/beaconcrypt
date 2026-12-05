-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureKnownMask
/-! Payload congruence through the original record sealing and finite send program. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}
variable {I : Type} {base : OracleSpec I}

/-- The selected-or-known whole-input view determines the actual raw seal and every common continuation. -/
theorem record_raw_seal_kept_suffix_congr {A K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (decode : RawDecoder)
    (material : Slot) (context : CtxRecordContext) (left right : Pqxdh.Bytes)
    (same : materialPlaintextView keep material left = materialPlaintextView keep material right)
    (before : SlotViewType n source P KemSK)
    (follow : Option CtxRomRecord × SlotViewType n source P KemSK → OracleComp ServiceSpec A) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedRecordRawSeal (source := source) decode material context left).run before >>= follow)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedRecordRawSeal (source := source) decode material context right).run before >>= follow)) := by
  let charged : Option CtxRomRecord × SlotViewType n source P KemSK → OracleComp ServiceSpec A := fun head =>
    follow (head.1, match head.1 with
      | none => head.2
      | some _ => recordRawSealViewedState (source := source) head.2)
  have body (plaintext : Pqxdh.Bytes) :
      (erasedRecordRawSeal (source := source) decode material context plaintext).run before >>= follow =
        erasedRecordSealWord (source := source) decode material context plaintext before >>= charged := by
    simp only [erasedRecordRawSeal, StateT.run, bind_map_left]
    rfl
  rw [body left, body right]
  simp only [simulateQ_bind]
  rw [record_seal_erased_congr keep kdf world stop direction position decode material context left right same before]

/-- The complete original AD guard, raw seal and writer use the payload only through the whole-input view. -/
theorem record_sealing_kept_suffix_congr {A K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (material : Slot) (sequence : U64) (context : RawCtxSourceSend.SealContext) (left right : Pqxdh.Bytes)
    (same : materialPlaintextView keep material left = materialPlaintextView keep material right)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK)
    (follow : ((Option Pqxdh.Bytes × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
      SlotViewType n source P KemSK) → OracleComp ServiceSpec A) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((((erasedRecordSealing (source := source) decode reserve ⟨material, sequence, {context with plaintext := left}⟩).run
        past).run before) >>= follow)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((((erasedRecordSealing (source := source) decode reserve ⟨material, sequence, {context with plaintext := right}⟩).run
        past).run before) >>= follow)) := by
  by_cases admitted : context.associatedData.length = 151
  · let tail : Option CtxRomRecord × SlotViewType n source P KemSK → OracleComp ServiceSpec A := fun head =>
      match head.1 with
      | none => follow ((none, past), head.2)
      | some record => ((erasedRecordWriter (source := source) reserve
          ⟨sequence, context.senderId, record.encode⟩).run past).run head.2 >>= follow
    have rawContext (plaintext : Pqxdh.Bytes) :
        Records.rawSealContext sequence {context with plaintext} admitted =
          Records.rawSealContext sequence context admitted := rfl
    have body (plaintext : Pqxdh.Bytes) :
        (((erasedRecordSealing (source := source) decode reserve ⟨material, sequence, {context with plaintext}⟩).run past).run
          before) >>= follow =
        (erasedRecordRawSeal (source := source) decode material
          (Records.rawSealContext sequence context admitted) plaintext).run before >>= tail := by
      simp only [erasedRecordSealing, StateT.run, dite_eq_left admitted, bind_assoc]
      rw [rawContext plaintext]
      apply bind_congr
      intro head
      dsimp only [tail]
      cases head.1 with
      | none => simp only [pure_bind]
      | some record => rfl
    rw [body left, body right]
    exact record_raw_seal_kept_suffix_congr keep kdf world stop direction position decode material
      (Records.rawSealContext sequence context admitted) left right same before tail
  · simp only [erasedRecordSealing, StateT.run, dite_eq_right admitted]

/-- Pure reply wrappers commute with the approved mask while preserving its failure event. -/
theorem maskKnownSeen_map {A B : Type} (f : A → B) (seen : Bool) (result : A) :
    Option.map f (maskKnownSeen seen result) = maskKnownSeen seen (f result) := by
  cases seen <;> rfl

/-- The approved mask is applied to the complete projected stamped outcome. -/
def maskStampedOutcome {A K C : Type}
    (result : A × (Nat × ((C × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReplayView K)))) :=
  maskKnownSeen result.2.2.1.2 result

/-- Actual record sealing has the same masked payload law for every material constructor and original AD refusal. -/
theorem record_sealing_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode sourceDecode : RawDecoder) (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (material : Slot) (sequence : U64) (context : RawCtxSourceSend.SealContext) (left right : Pqxdh.Bytes)
    (same : keep left = keep right)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskStampedOutcome <$>
      (Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        ((simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((erasedRecordSealing (source := source) sourceDecode reserve ⟨material, sequence, {context with plaintext := left}⟩).run
              past).run beforeWord))).run (next, (counter, false), before))) =ᵈ
    maskStampedOutcome <$>
      (Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        ((simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((erasedRecordSealing (source := source) sourceDecode reserve ⟨material, sequence, {context with plaintext := right}⟩).run
              past).run beforeWord))).run (next, (counter, false), before))) := by
  cases material with
  | hidden nonce =>
    have summary : materialPlaintextView keep (.hidden nonce) left = materialPlaintextView keep (.hidden nonce) right :=
      congrArg Sum.inr same
    have kept := record_sealing_kept_suffix_congr keep kdf world stop direction position sourceDecode reserve
      (.hidden nonce) sequence context left right summary past beforeWord (fun result => pure result)
    simp only [bind_pure] at kept
    have safeLeft := finish_evaluate_retained kdf world stop direction position _
      (erased_record_sealing_queries sourceDecode reserve ⟨.hidden nonce, sequence, {context with plaintext := left}⟩ past beforeWord)
    have safeRight := finish_evaluate_retained kdf world stop direction position _
      (erased_record_sealing_queries sourceDecode reserve ⟨.hidden nonce, sequence, {context with plaintext := right}⟩ past beforeWord)
    rw [retained_stamped_known_program_view keep fits (pairKnownSeen stamp) (pairKnownSeen_class stamp respects)
        decode crypto _ safeLeft,
      retained_stamped_known_program_view keep fits (pairKnownSeen stamp) (pairKnownSeen_class stamp respects)
        decode crypto _ safeRight, kept]
  | known value =>
    by_cases admitted : context.associatedData.length = 151
    · let projectLower :
          (((Option Pqxdh.Bytes × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
            SlotViewType n source P KemSK) ×
            (Nat × ((C × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)))) →
          (((Option Pqxdh.Bytes × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
            SlotViewType n source P KemSK) ×
            (Nat × ((C × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReplayView K)))) :=
        Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep))))
      have shape (work : ProbComp
          (((Option Pqxdh.Bytes × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
            SlotViewType n source P KemSK) ×
            (Nat × ((C × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))))) :
          maskStampedOutcome <$> (projectLower <$> work) =
            (fun result => maskKnownSeen result.2.2.1.2 (projectLower result)) <$> work := by
        rw [Functor.map_map]
        rfl
      have escapedLeft := known_sealing_suffix_masked stamp decode sourceDecode crypto kdf world stop direction position value reserve
        sequence {context with plaintext := left} admitted past beforeWord (fun result => pure result)
        next counter false before projectLower
      have escapedRight := known_sealing_suffix_masked stamp decode sourceDecode crypto kdf world stop direction position value reserve
        sequence {context with plaintext := right} admitted past beforeWord (fun result => pure result)
        next counter false before projectLower
      simp only [bind_pure] at escapedLeft escapedRight
      change maskStampedOutcome <$> (projectLower <$> _) =ᵈ maskStampedOutcome <$> (projectLower <$> _)
      rw [shape, shape]
      exact escapedLeft.trans escapedRight.symm
    · simp only [erasedRecordSealing, StateT.run, dite_eq_right admitted]
      exact _root_.EvalDistEq.refl _

/-- The original send-seal metadata wrapper preserves the same total masked payload law. -/
theorem record_send_seal_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode sourceDecode : RawDecoder) (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Seal ChainH ChainH Slot RawCtxSourceSend.SealContext) (left right : Pqxdh.Bytes)
    (same : keep left = keep right)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskStampedOutcome <$>
      (Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        ((simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((erasedRecordSendSeal (source := source) sourceDecode reserve
              {pending with context := {pending.context with plaintext := left}}).run past).run beforeWord))).run
          (next, (counter, false), before))) =ᵈ
    maskStampedOutcome <$>
      (Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        ((simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((erasedRecordSendSeal (source := source) sourceDecode reserve
              {pending with context := {pending.context with plaintext := right}}).run past).run beforeWord))).run
          (next, (counter, false), before))) := by
  let wrap : ((Option Pqxdh.Bytes × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
      SlotViewType n source P KemSK) →
      ((Option RawCtxSourceSend.Encrypted × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
        SlotViewType n source P KemSK) := fun result =>
    ((Option.map (fun ciphertext => ⟨ciphertext, pending.context.targetId, pending.sequence⟩) result.1.1,
      result.1.2), result.2)
  have body (plaintext : Pqxdh.Bytes) :
      ((erasedRecordSendSeal (source := source) sourceDecode reserve
        {pending with context := {pending.context with plaintext}}).run past).run beforeWord =
      wrap <$> (((erasedRecordSealing (source := source) sourceDecode reserve
        ⟨pending.material, pending.sequence, {pending.context with plaintext}⟩).run past).run beforeWord) := by
    simp only [erasedRecordSendSeal, StateT.run_map]
    rfl
  rw [body left, body right]
  simp only [simulateQ_map, StateT.run_map]
  have mapped := (record_sealing_payload_masked keep stamp respects kdf world stop direction position fits decode sourceDecode crypto
    reserve pending.material pending.sequence pending.context left right same past beforeWord next counter before).map
    (Option.map (Prod.map wrap id))
  simp only [Functor.map_map, maskStampedOutcome, maskKnownSeen_map, Prod.map, id_eq] at mapped ⊢
  convert mapped using 1

/-- The original requested send runs its same charged KDF and then the masked payload-dependent seal. -/
theorem record_requested_send_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode sourceDecode : RawDecoder) (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Kdf ChainH ChainH Slot RawCtxSourceSend.SealContext) (left right : Pqxdh.Bytes)
    (same : keep left = keep right)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskStampedOutcome <$>
      (Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        ((simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((simulateQ (erasedRecordSendLabels (source := source) sourceDecode reserve)
              (RawCtxChainSend.program (.requested {pending with context := {pending.context with plaintext := left}}))).run past).run
                beforeWord))).run (next, (counter, false), before))) =ᵈ
    maskStampedOutcome <$>
      (Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        ((simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((simulateQ (erasedRecordSendLabels (source := source) sourceDecode reserve)
              (RawCtxChainSend.program (.requested {pending with context := {pending.context with plaintext := right}}))).run past).run
                beforeWord))).run (next, (counter, false), before))) := by
  let reply := recordPureStep kdf world direction position pending.request
  let prepared := RawCtxChainSend.ready pending reply
  let reached := recordKdfViewedState (source := source) beforeWord
  let wrap : ((Option RawCtxSourceSend.Encrypted × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
      SlotViewType n source P KemSK) →
      (((Kernel × Option RawCtxSourceSend.Encrypted) × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
        SlotViewType n source P KemSK) := fun result =>
    (((prepared.advanced, result.1.1), result.1.2), result.2)
  have derived : simulateQ (evaluateCells kdf world stop direction position)
      (((StateT.lift (erasedRecordDerive (source := source) pending.request) :
        StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
          (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)) (ChainH × Slot)).run past).run beforeWord) =
      pure ((reply, past), reached) := by
    rw [Aux.nested_lift_run, simulateQ_map, record_erased_derive_exact, map_pure]
  have body (plaintext : Pqxdh.Bytes) :
      simulateQ (evaluateCells kdf world stop direction position)
        (((simulateQ (erasedRecordSendLabels (source := source) sourceDecode reserve)
          (RawCtxChainSend.program (.requested {pending with context := {pending.context with plaintext}}))).run past).run beforeWord) =
      wrap <$> simulateQ (evaluateCells kdf world stop direction position)
        (((erasedRecordSendSeal (source := source) sourceDecode reserve
          {prepared with context := {prepared.context with plaintext}}).run past).run reached) := by
    simp only [RawCtxChainSend.program, simulateQ_bind, simulateQ_map, simulateQ_query,
      OracleSpec.query, OracleQuery.input_mk, OracleQuery.cont_mk, id_map,
      erasedRecordSendLabels, StateT.run_bind, StateT.run_map, bind_pure_comp]
    rw [derived]
    simp only [pure_bind]
    rfl
  rw [body left, body right]
  simp only [simulateQ_map, StateT.run_map]
  have mapped := (record_send_seal_payload_masked keep stamp respects kdf world stop direction position fits decode sourceDecode crypto
    reserve prepared left right same past reached next counter before).map (Option.map (Prod.map wrap id))
  simp only [Functor.map_map, maskStampedOutcome, maskKnownSeen_map, Prod.map, id_eq] at mapped ⊢
  convert mapped using 1

/-- The original total send preserves the masked payload law, including exhausted control and every failed seal. -/
theorem record_send_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode sourceDecode : RawDecoder) (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext) (left right : Pqxdh.Bytes)
    (same : keep left = keep right)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskStampedOutcome <$>
      (Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        ((simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((erasedRecordSend (source := source) sourceDecode reserve entry {context with plaintext := left}).run past).run
                beforeWord))).run (next, (counter, false), before))) =ᵈ
    maskStampedOutcome <$>
      (Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        ((simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((erasedRecordSend (source := source) sourceDecode reserve entry {context with plaintext := right}).run past).run
                beforeWord))).run (next, (counter, false), before))) := by
  let replace (plaintext : Pqxdh.Bytes) :
      RawCtxChainSend.Start ChainH ChainH Slot RawCtxSourceSend.SealContext →
        RawCtxChainSend.Start ChainH ChainH Slot RawCtxSourceSend.SealContext
    | .exhausted kernel saved => .exhausted kernel {saved with plaintext}
    | .requested pending => .requested {pending with context := {pending.context with plaintext}}
  have begun (plaintext : Pqxdh.Bytes) :
      RawCtxChainSend.beginSend entry {context with plaintext} =
        replace plaintext <$> RawCtxChainSend.beginSend entry context := by
    simp only [RawCtxChainSend.beginSend, map_bind]
    congr 1
    funext advanced
    cases advanced.sequence
    all_goals simp only [map_bind, apply_ite, RawCtxMaterialInterpretation.rust_map_ok, replace]
  have normal (plaintext : Pqxdh.Bytes) :
      RawCtxChainSend.normalBegin entry {context with plaintext} =
        replace plaintext (RawCtxChainSend.normalBegin entry context) := by
    apply RustM.ok.inj
    calc
      .ok (RawCtxChainSend.normalBegin entry {context with plaintext}) =
          RawCtxChainSend.beginSend entry {context with plaintext} :=
        (RawCtxChainSend.normalBegin_exact _ _).symm
      _ = replace plaintext <$> RawCtxChainSend.beginSend entry context := begun plaintext
      _ = .ok (replace plaintext (RawCtxChainSend.normalBegin entry context)) := by
        rw [RawCtxChainSend.normalBegin_exact]
        rfl
  simp only [erasedRecordSend, RawCtxChainSend.execute]
  rw [normal left, normal right]
  cases started : RawCtxChainSend.normalBegin entry context with
  | exhausted kernel saved =>
      simp only [replace, RawCtxChainSend.program, simulateQ_pure, StateT.run_pure]
      exact EvalDistEq.refl _
  | requested pending =>
      exact record_requested_send_payload_masked keep stamp respects kdf world stop direction position fits
        decode sourceDecode crypto reserve pending left right same past beforeWord next counter before

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_kept_suffix_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_kept_suffix_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_kept_suffix_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_kept_suffix_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskStampedOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskStampedOutcome

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_payload_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskKnownSeen_map' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskKnownSeen_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_seal_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_seal_payload_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_requested_send_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_requested_send_payload_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_payload_masked

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_kept_suffix_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_seal_erased_congr]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_kept_suffix_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_kept_suffix_congr]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_payload_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_kept_suffix_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_sealing_suffix_masked,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_stamped_known_program_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_seal_payload_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_payload_masked]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_requested_send_payload_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_seal_payload_masked,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_derive_exact]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_payload_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_requested_send_payload_masked]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
