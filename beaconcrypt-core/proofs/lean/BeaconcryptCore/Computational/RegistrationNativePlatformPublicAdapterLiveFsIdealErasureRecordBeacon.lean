-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordHandler
/-! The actual Beacon record phase wrapper keeps its inactive behavior and selects the original established owner from the same shell, kernel and physical attempt count. Publication preserves that shell and uses the actual reached owner kernel and attempts, with frames and full charged local state kept joint. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The literal established Beacon input keeps the distinct sender and expected server coordinates and the original physical attempts. -/
def recordBeaconSelected (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : Kernel) (attempts : Nat) :
    Records.RecordOwner Unit :=
  ⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, (), attempts⟩

/-- The unconditional actual Beacon step exposes only its thin phase selection and publication, preserving its original owner callback. -/
theorem record_beacon_step
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (before : Records.RecordBeacon) :
    (Records.beaconRecords (n := n) (source := source) (KemSK := KemSK) reserve read query).run before =
    (match before.1 with
    | .inactive _ => match query with
        | .inl _ => pure (none, before)
        | .inr _ => pure (core.option.Option.None, (before.1, before.2 + 1))
    | .established shell kernel =>
      (fun result => (result.1, (.established shell result.2.kernel, result.2.rawAttempts))) <$>
        (Records.ownerHandler reserve shell.identityKeyId read query).run (recordBeaconSelected shell kernel before.2)) := by
  unfold Records.beaconRecords RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler
  simp only [bind_pure_comp]
  rcases before with ⟨phase, attempts⟩
  cases phase with
  | inactive phase => cases query <;> rfl
  | established shell kernel => rfl

/-- The actual phase selects no receive argument while inactive, or the SAME original established owner's computed argument. -/
noncomputable def recordBeaconArguments
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (beacon : Records.RecordBeacon)
    (before : SlotViewType n source P KemSK) :
    Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :=
  match beacon.1 with
  | .inactive _ => none
  | .established shell kernel => recordOwnerArguments (source := source) kdf world direction position decode query
      (recordBeaconSelected shell kernel beacon.2) before

/-- The kept actual Beacon phase wrapper preserves inactive counters or publishes the SAME reached established owner and original shell. -/
noncomputable def erasedRecordBeaconQuery {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (beacon : Records.RecordBeacon)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    OracleComp (ErasedKnownSpec Kept)
      (((RecordOwnerReplyAt Kept (recordBeaconArguments (source := source) kdf world direction position decode query beacon before) query ×
          Records.RecordBeacon) × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
        SlotViewType n source P KemSK) :=
  match beacon with
  | (.inactive phase, attempts) => match query with
      | .inl _ => pure (((none, (.inactive phase, attempts)), frames), before)
      | .inr _ => pure (((none, (.inactive phase, attempts + 1)), frames), before)
  | (.established shell kernel, attempts) =>
    (fun result => (((result.1.1.1,
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase.established shell result.1.1.2.kernel,
          result.1.1.2.rawAttempts)), result.1.2), result.2)) <$>
      erasedRecordOwnerQuery (source := source) keep kdf world stop direction position reserve shell.identityKeyId decode query
        (recordBeaconSelected shell kernel attempts) frames before

/-- The COMPLETE actual Beacon record phase wrapper keeps its SAME actual reply/phase/kernel/rawAttempts/ALL Frames/full charged state and replay/BOTH counters jointly. -/
theorem record_beacon_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frameDecode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (beacon : Records.RecordBeacon)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let arguments := recordBeaconArguments (source := source) kdf world direction position frameDecode query beacon (slotView direction position before)
    Prod.map
      (Prod.map (Prod.map (Prod.map (recordOwnerReplyViewAt keep arguments query) id) id) (slotView direction position))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((Records.beaconRecords reserve frameDecode query).run beacon).run frames).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (erasedRecordBeaconQuery (source := source) keep kdf world stop direction position reserve frameDecode query beacon frames
        (slotView direction position before))).run (next, replay.1, receiveView keep replay.2) := by
  rcases beacon with ⟨phase, attempts⟩
  cases phase with
  | inactive phase =>
    rw [record_beacon_step (source := source)]
    cases query <;>
      simp [recordBeaconArguments, erasedRecordBeaconQuery,
        recordOwnerReplyViewAt, RecordOwnerReplyAt, recordOpenReplyViewAt, Prod.map]
  | established shell kernel =>
    have law := record_owner_handler_compiled keep direction position fits decode crypto kdf world stop reserve
      shell.identityKeyId frameDecode query (recordBeaconSelected shell kernel attempts) frames before next replay
    have mapped := congrArg (Functor.map (fun result =>
      ((((result.1.1.1.1, (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase.established shell result.1.1.1.2.kernel, result.1.1.1.2.rawAttempts)), result.1.1.2), result.1.2), result.2))) law
    simpa [record_beacon_step, recordBeaconArguments, erasedRecordBeaconQuery, StateT.run_map,
      simulateQ_map, Functor.map_map, Function.comp_def, Prod.map] using mapped

/-- The COMPLETE actual Beacon record phase wrapper keeps its SAME actual reply/phase/kernel/rawAttempts/ALL Frames/full charged state and approved stamp/replay/BOTH counters jointly. -/
theorem record_beacon_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frameDecode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (beacon : Records.RecordBeacon)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    let arguments := recordBeaconArguments (source := source) kdf world direction position frameDecode query beacon (slotView direction position before)
    Prod.map
      (Prod.map (Prod.map (Prod.map (recordOwnerReplyViewAt keep arguments query) id) id) (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((Records.beaconRecords reserve frameDecode query).run beacon).run frames).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (erasedRecordBeaconQuery (source := source) keep kdf world stop direction position reserve frameDecode query beacon frames
        (slotView direction position before))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  rcases beacon with ⟨phase, attempts⟩
  cases phase with
  | inactive phase =>
    rw [record_beacon_step (source := source)]
    cases query <;>
      simp [recordBeaconArguments, erasedRecordBeaconQuery,
        recordOwnerReplyViewAt, RecordOwnerReplyAt, recordOpenReplyViewAt, Prod.map]
  | established shell kernel =>
    have law := record_owner_handler_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop reserve
      shell.identityKeyId frameDecode query (recordBeaconSelected shell kernel attempts) frames before next replay
    have mapped := congrArg (Functor.map (fun result =>
      ((((result.1.1.1.1, (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase.established shell result.1.1.1.2.kernel, result.1.1.1.2.rawAttempts)), result.1.1.2), result.1.2), result.2))) law
    simpa [record_beacon_step, recordBeaconArguments, erasedRecordBeaconQuery, StateT.run_map,
      simulateQ_map, Functor.map_map, Function.comp_def, Prod.map] using mapped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordBeaconSelected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordBeaconSelected
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordBeaconArguments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordBeaconArguments
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordBeaconQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordBeaconQuery
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordBeaconArguments includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordBeaconSelected,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordOwnerArguments]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordBeaconQuery includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordBeaconSelected,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordOwnerQuery]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
