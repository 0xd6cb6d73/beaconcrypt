-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordPhysicalBeacon
/-! The original four-command physical Records dispatch retains its actual optional reply and full reached state through BOTH compilers. Server/Beacon selection, dynamic classification, publication and native billing are supplied internally by the actual component laws. -/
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

/-- Actual four-command reply carrier, with Server and Beacon metadata supplied by the actual dispatch. -/
def RecordWorldReplyAt (Kept : Type)
    (arguments : Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)) :
    PqxdhRecordLiftInterface.RecordQuery → Type
  | .inl query => RecordOwnerReplyAt Kept arguments (recordServerOwnerQuery query)
  | .inr (_, query) => RecordOwnerReplyAt Kept arguments query

/-- The actual four-command reply map preserves send replies and applies only the internally computed receive classification. -/
def recordWorldReplyViewAt {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (arguments : Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)) :
    (query : PqxdhRecordLiftInterface.RecordQuery) →
      (PqxdhRecordLiftInterface.RecordSpec .O).Range query → RecordWorldReplyAt Kept arguments query
  | .inl (.inl input) => recordServerReplyViewAt keep arguments (.inl input)
  | .inl (.inr raw) => recordServerReplyViewAt keep arguments (.inr raw)
  | .inr (_, .inl plaintext) => recordOwnerReplyViewAt keep arguments (.inl plaintext)
  | .inr (_, .inr raw) => recordOwnerReplyViewAt keep arguments (.inr raw)

/-- Actual dispatch computes reply arguments from the literal entering physical Server or selected Beacon. -/
noncomputable def recordWorldArguments
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (route : RawCtxServerRouting.SenderDecoder)
    (frameDecode : RawCtxReceive.FrameDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : SlotViewType n source P KemSK) :
    Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :=
  match query with
  | .inl query => recordPhysicalServerArgumentsAt (source := source) kdf world direction position route frameDecode query
      before before.1.1.1.world.world.server
  | .inr (owner, query) => recordPhysicalBeaconArgumentsAt (source := source) kdf world direction position frameDecode owner query
      before (recordPhysicalOwners (source := source) before)[owner]?

/-- Literal four-command erased work reuses the actual physical Server/Beacon computations and full state. -/
noncomputable def erasedRecordWorld {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : SlotViewType n source P KemSK) :
    OracleComp (ErasedKnownSpec Kept)
      (RecordWorldReplyAt Kept (recordWorldArguments (source := source) kdf world direction position route frameDecode query before)
        query × SlotViewType n source P KemSK) :=
  match query with
  | .inl query => erasedRecordPhysicalServer (source := source) keep kdf world stop direction position reserve route frameDecode query before
  | .inr (owner, query) => erasedRecordPhysicalBeacon (source := source) keep kdf world stop direction position reserve frameDecode owner query before

/-- The complete original four-command physical Records ordinary compiler has only the existing final conditions. -/
theorem record_world_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let arguments := recordWorldArguments (source := source) kdf world direction position route frameDecode query
      (slotView direction position before)
    Prod.map
      (Prod.map (recordWorldReplyViewAt keep arguments query) (slotView direction position))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Records.recordWorldQuery reserve route frameDecode query).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (erasedRecordWorld (source := source) keep kdf world stop direction position reserve route frameDecode query
        (slotView direction position before))).run (next, replay.1, receiveView keep replay.2) := by
  cases query with
  | inl serverQuery =>
    cases serverQuery with
    | inl input =>
      exact record_physical_server_compiled keep direction position fits decode crypto kdf world stop
          reserve route frameDecode (.inl input) before next replay
    | inr raw =>
      exact record_physical_server_compiled keep direction position fits decode crypto kdf world stop
          reserve route frameDecode (.inr raw) before next replay
  | inr ownerQuery =>
    rcases ownerQuery with ⟨owner, ownerQuery⟩
    cases ownerQuery with
    | inl plaintext =>
      exact record_physical_beacon_compiled keep direction position fits decode crypto kdf world stop
          reserve frameDecode owner (.inl plaintext) before next replay
    | inr raw =>
      exact record_physical_beacon_compiled keep direction position fits decode crypto kdf world stop
          reserve frameDecode owner (.inr raw) before next replay

/-- The complete original four-command physical Records stamped compiler has only the existing final conditions. -/
theorem record_world_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    let arguments := recordWorldArguments (source := source) kdf world direction position route frameDecode query
      (slotView direction position before)
    Prod.map
      (Prod.map (recordWorldReplyViewAt keep arguments query) (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Records.recordWorldQuery reserve route frameDecode query).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (erasedRecordWorld (source := source) keep kdf world stop direction position reserve route frameDecode query
        (slotView direction position before))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  cases query with
  | inl serverQuery =>
    cases serverQuery with
    | inl input =>
      exact record_physical_server_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop
          reserve route frameDecode (.inl input) before next replay
    | inr raw =>
      exact record_physical_server_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop
          reserve route frameDecode (.inr raw) before next replay
  | inr ownerQuery =>
    rcases ownerQuery with ⟨owner, ownerQuery⟩
    cases ownerQuery with
    | inl plaintext =>
      exact record_physical_beacon_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop
          reserve frameDecode owner (.inl plaintext) before next replay
    | inr raw =>
      exact record_physical_beacon_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop
          reserve frameDecode owner (.inr raw) before next replay

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RecordWorldReplyAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RecordWorldReplyAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordWorldReplyViewAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordWorldReplyViewAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordWorldArguments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordWorldArguments
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordWorld
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_world_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_world_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_world_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_world_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordWorldReplyViewAt includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordServerReplyViewAt,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordOwnerReplyViewAt]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordWorldArguments includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPhysicalServerArgumentsAt,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPhysicalBeaconArgumentsAt]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordWorld includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPhysicalServer,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPhysicalBeacon]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_world_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_server_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_beacon_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_world_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_server_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_beacon_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
