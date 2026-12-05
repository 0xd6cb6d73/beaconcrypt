-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordLeaf
/-! Raw receive publication branches only on rejection or successful opening. Mapping the successful whole plaintext preserves the original rollback or cached/future kernel publication and the same reply metadata. These local return maps retain the complete original finite derive path. -/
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
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening RawCtxMaterialInterpretation RawCtxChainInterpretation
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual interpreted opening retains the same rollback or cached/future publication when only its successful reply is mapped. -/
theorem record_finish_return_map {Send Receive Material Context A B : Type}
    (pending : Opening Send Receive Material Context) (reply : core.option.Option A) (post : A → B) :
    RawCtxInterpretedOpening.finish pending (RawCtxOwnerResult.mapReply post reply) = (do
      let result ← RawCtxInterpretedOpening.finish pending reply
      ok (result.1, RawCtxOwnerResult.mapReply post result.2)) := by
  cases reply <;> cases prepared : pending.prepared <;>
    simp only [RawCtxInterpretedOpening.finish, RawCtxOwnerResult.mapReply, prepared, bind_assoc, bind_tc_ok]

/-- The exact total receive finish preserves the same kernel and maps only the successful optional reply. -/
theorem record_normal_finish_return_map {Send Receive Material Context A B : Type}
    (pending : Opening Send Receive Material Context) (reply : core.option.Option A) (post : A → B) :
    RawCtxChainReceive.normalFinish pending (RawCtxOwnerResult.mapReply post reply) =
      Prod.map id (RawCtxOwnerResult.mapReply post) (RawCtxChainReceive.normalFinish pending reply) := by
  have same := record_finish_return_map pending reply post
  rw [RawCtxChainReceive.normalFinish_exact, RawCtxChainReceive.normalFinish_exact, bind_tc_ok] at same
  injection same

/-- The receiving program keeps every KDF query and maps only the successful reply of its original opening query. -/
noncomputable def recordReceiveReturnMap {Send Receive Material Context A B : Type} (post : A → B) :
    QueryImpl (RawCtxChainReceive.ReceiveSpec Send Receive Material Context B)
      (OracleComp (RawCtxChainReceive.ReceiveSpec Send Receive Material Context A))
  | .inl request => (RawCtxChainReceive.ReceiveSpec Send Receive Material Context A).query (.inl request)
  | .inr pending => RawCtxOwnerResult.mapReply post <$>
      (RawCtxChainReceive.ReceiveSpec Send Receive Material Context A).query (.inr pending)

/-- The complete original finite skip path and kernel are retained; only the successful final plaintext is mapped. -/
theorem record_receive_program_return_map {Send Receive Material Context A B : Type} (post : A → B)
    (effect : RawCtxChainReceive.Effect Send Receive Material Context) :
    Prod.map id (RawCtxOwnerResult.mapReply post) <$>
      RawCtxChainReceive.program (Plaintext := A) effect =
    simulateQ (recordReceiveReturnMap post) (RawCtxChainReceive.program (Plaintext := B) effect) := by
  cases effect with
  | rejected entry context =>
    simp only [RawCtxChainReceive.program, simulateQ_pure, map_pure]
    rfl
  | openRequested pending =>
    simp only [RawCtxChainReceive.program, simulateQ_bind, simulateQ_query, OracleSpec.query,
      OracleQuery.input_mk, OracleQuery.cont_mk, id_eq, recordReceiveReturnMap,
      simulateQ_pure, map_bind, map_pure, bind_map_left, record_normal_finish_return_map]
    rfl
  | kdfRequested pending =>
    simp only [RawCtxChainReceive.program, simulateQ_bind, simulateQ_query, recordReceiveReturnMap, map_bind]
    congr 1
    funext reply
    exact record_receive_program_return_map post (RawCtxChainReceive.normalResume pending reply)
termination_by RawCtxChainReceive.effectRank effect
decreasing_by exact RawCtxChainReceive.normalResume_rank _ _

/-- The actual receive entry point has the identical complete kernel and finite callback path under the successful-reply map. -/
theorem record_receive_execute_return_map {Send Receive Material Context A B : Type} (post : A → B)
    (kernel : RefinedRatchet Send Receive Material) (target : Std.U64) (context : Context) :
    Prod.map id (RawCtxOwnerResult.mapReply post) <$>
      RawCtxChainReceive.execute (Plaintext := A) kernel target context =
    simulateQ (recordReceiveReturnMap post)
      (RawCtxChainReceive.execute (Plaintext := B) kernel target context) :=
  record_receive_program_return_map post (RawCtxChainReceive.normalBegin kernel target context)

/-- A selected raw decrypted reply keeps its whole plaintext view and both metadata fields; known replies remain verbatim. -/
def RecordDecrypted (Kept : Type) : Slot → Type
  | .hidden _ => Kept × Std.U64 × Std.U64
  | .known _ => RawCtxWholeOwner.Decrypted

/-- The kept view changes only the actual selected whole plaintext, retaining original sender and sequence. -/
def recordDecryptedView {Kept : Type} (keep : Pqxdh.Bytes → Kept) (material : Slot) :
    RawCtxWholeOwner.Decrypted → RecordDecrypted Kept material :=
  match material with
  | .hidden _ => fun reply => (keep reply.plaintext, reply.keyId, reply.sequence)
  | .known _ => id

/-- The erased raw wrapper uses the SAME optional opening and literal sender/sequence, with no suffix projection. -/
def recordPayloadDecrypted {Kept : Type} (material : Slot) (sender sequence : Std.U64) :
    PayloadReply Kept material → Option (RecordDecrypted Kept material) :=
  match material with
  | .hidden _ => Option.map (fun plaintext => (plaintext, sender, sequence))
  | .known _ => Option.map (fun plaintext => RawCtxWholeOwner.Decrypted.mk plaintext sender sequence)

/-- Exact decrypted wrapping commutes with the approved whole-plaintext map, including the original None reply. -/
theorem record_decrypted_reply_map {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) (reply : Option Pqxdh.Bytes) :
    Option.map (recordDecryptedView keep input.material)
      (RawCtxOwnerResult.mapReply (RawCtxInterpretedArguments.decrypted input) reply) =
    recordPayloadDecrypted input.material input.context.frame.sender input.sequence
      (payloadReplyView keep input.material reply) := by
  cases input with
  | mk material sequence context => cases material <;> cases reply <;> rfl

/-- The selected decrypted wrapper retains the incoming attempted-frame list and the SAME reached erased opening state. -/
noncomputable def erasedRecordDecrypted {Kept : Type}
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (StateT (SlotViewType n source P KemSK) (OracleComp (ErasedKnownSpec Kept)))
      (Option (RecordDecrypted Kept input.material)) := fun frames before =>
  (fun result => ((recordPayloadDecrypted input.material input.context.frame.sender input.sequence result.1, frames), result.2)) <$>
    (erasedRecordOpening (source := source) input).run before

/-- The actual raw decrypted callback keeps the whole selected plaintext, sender/sequence, attempted frames and full reached local state jointly. -/
theorem record_decrypted_opening_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map
      (Prod.map (Prod.map (Option.map (recordDecryptedView keep input.material)) id) (slotView direction position))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((RawCtxOwnerResult.mapReply (RawCtxInterpretedArguments.decrypted input) <$>
            Records.opening input).run frames).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (((erasedRecordDecrypted (source := source) input).run frames).run (slotView direction position before))).run
        (next, replay.1, receiveView keep replay.2) := by
  have map_apply {A B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
      (post : A → B) (work : StateT S m A) (state : S) :
      (post <$> work) state = (fun result => (post result.1, result.2)) <$> work state :=
    StateT.run_map post work state
  have law := record_opening_compiled keep direction position fits decode crypto kdf world stop input before next replay
  have mapped := congrArg (Functor.map (fun result =>
    (((recordPayloadDecrypted input.material input.context.frame.sender input.sequence result.1.1, frames), result.1.2), result.2))) law
  simpa only [erasedRecordDecrypted, Records.opening, StateT.run, StateT.run_map, map_apply,
    simulateQ_map, Functor.map_map, Function.comp_def, Prod.map, Prod.map_apply, id_eq, record_decrypted_reply_map] using mapped

/-- The SAME actual decrypted callback also retains the approved class stamp and BOTH original counters jointly. -/
theorem record_decrypted_opening_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map
      (Prod.map (Prod.map (Option.map (recordDecryptedView keep input.material)) id) (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((RawCtxOwnerResult.mapReply (RawCtxInterpretedArguments.decrypted input) <$>
            Records.opening input).run frames).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (((erasedRecordDecrypted (source := source) input).run frames).run (slotView direction position before))).run
        (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  have map_apply {A B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
      (post : A → B) (work : StateT S m A) (state : S) :
      (post <$> work) state = (fun result => (post result.1, result.2)) <$> work state :=
    StateT.run_map post work state
  have law := record_opening_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop input before next replay
  have mapped := congrArg (Functor.map (fun result =>
    (((recordPayloadDecrypted input.material input.context.frame.sender input.sequence result.1.1, frames), result.1.2), result.2))) law
  simpa only [erasedRecordDecrypted, Records.opening, StateT.run, StateT.run_map, map_apply,
    simulateQ_map, Functor.map_map, Function.comp_def, Prod.map, Prod.map_apply, id_eq, record_decrypted_reply_map] using mapped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_finish_return_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_finish_return_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_normal_finish_return_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_normal_finish_return_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordReceiveReturnMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordReceiveReturnMap
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_program_return_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_program_return_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_execute_return_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_execute_return_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RecordDecrypted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RecordDecrypted
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordDecryptedView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordDecryptedView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPayloadDecrypted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPayloadDecrypted
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_decrypted_reply_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_decrypted_reply_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordDecrypted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordDecrypted
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_decrypted_opening_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_decrypted_opening_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_decrypted_opening_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_decrypted_opening_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_normal_finish_return_map includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_finish_return_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_program_return_map includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_normal_finish_return_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_decrypted_opening_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_decrypted_reply_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_decrypted_opening_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_decrypted_reply_map]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
