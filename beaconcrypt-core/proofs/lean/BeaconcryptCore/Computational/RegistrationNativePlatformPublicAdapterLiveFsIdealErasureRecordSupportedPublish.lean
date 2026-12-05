-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordPublishView
/-! Actual supported results of BOTH original compiled Beacon computations supply local physical-publication class conditions internally. The SAME reached state and EACH OWN saved read remain intact. -/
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

/-- A map may be replaced at every actual supported result of ONE computation. -/
theorem record_map_congr_at_support {I A B : Type} {spec : OracleSpec I} (work : OracleComp spec A)
    (f g : A → B) (same : ∀ actual ∈ support work, f actual = g actual) :
    f <$> work = g <$> work := by
  have joined := OracleComp.bind_congr_of_forall_mem_support work
    (f := fun actual => pure (f actual)) (g := fun actual => pure (g actual))
    (fun actual observed => congrArg pure (same actual observed))
  simpa only [bind_pure_comp] using joined

/-- A forward map of ONE actual supported result supplies its observed view; this neither inverts the source nor selects another execution. -/
theorem record_tag_of_observed_map {I A B T : Type} {spec : OracleSpec I} (work : OracleComp spec A)
    (view : A → B) (tag : B → T) (fixed : T)
    (held : (fun actual => (tag actual, actual)) <$> (view <$> work) =
      (fun actual => (fixed, actual)) <$> (view <$> work))
    {actual : A} (observed : actual ∈ support work) : tag (view actual) = fixed := by
  have mapped : view actual ∈ support (PFunctor.FreeM.map view work) := by
    rw [OracleComp.support_freeM_map]
    exact ⟨actual, observed, rfl⟩
  exact record_tag_at_support (view <$> work) tag fixed held mapped

/-- The selected physical entry and the SAME result's exact table/class facts supply every local publication lookup condition. -/
theorem record_slot_publication_of_joint_tag (direction : Direction) (position owner : Nat)
    (entered : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase Kernel)
    (attempts : Nat) (storage : Records.RecordBeacon)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before reached : State n source P KemSK)
    (selected : before.1.1.server.world.world.owners[owner]? = some entered)
    (tableEq : recordPhysicalOwners (source := source) (slotView direction position reached) =
      recordPhysicalOwners (source := source) (slotView direction position before))
    (classEq : recordBeaconInitialClass storage = recordBeaconInitialClass (entered, attempts)) :
    slotView direction position (Records.publishBeaconRecord owner storage frames reached) =
      publishViewedBeaconRecord (source := source) owner storage frames (slotView direction position reached) := by
  have phases : recordPhaseInitialClass storage.1 = recordPhaseInitialClass entered := by
    calc
      _ = recordBeaconInitialClass (storage.1, storage.2) :=
        (record_phase_initial_class_attempts storage.1 storage.2).symm
      _ = recordBeaconInitialClass (entered, attempts) := classEq
      _ = _ := record_phase_initial_class_attempts entered attempts
  apply slotView_publishBeaconRecord
  intro index
  change recordPhaseInitialClass <$>
      ((recordPhysicalOwners (source := source) (slotView direction position reached)).set owner storage.1)[index]? =
    recordPhaseInitialClass <$> (recordPhysicalOwners (source := source) (slotView direction position reached))[index]?
  rw [tableEq]
  exact record_phase_class_lookup_set (recordPhysicalOwners (source := source) (slotView direction position before))
    owner index entered storage.1 selected phases

/-- ONE actual supported result of the original ordinary compiler supplies the literal publication view equation internally; selected is the local physical admission branch. -/
theorem record_beacon_supported_compiled_publication {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frameDecode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (owner : Nat) (entered : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase Kernel)
    (attempts : Nat) (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (selected : before.1.1.server.world.world.owners[owner]? = some entered) :
    ∀ result ∈ support ((simulateQ (randomKnownReduction decode crypto)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((((Records.beaconRecords reserve frameDecode query).run (entered, attempts)).run frames).run before))).run (next, replay)),
      slotView direction position (Records.publishBeaconRecord owner result.1.1.1.2 result.1.1.2 result.1.2) =
        publishViewedBeaconRecord (source := source) owner result.1.1.1.2 result.1.1.2
          (slotView direction position result.1.2) := by
  intro result observed
  have held := record_beacon_compiled_joint_physical_owners_initial_tag keep direction position fits decode crypto kdf world stop
    reserve frameDecode query (entered, attempts) frames before next replay
  have sourceEq := record_beacon_compiled keep direction position fits decode crypto kdf world stop
    reserve frameDecode query (entered, attempts) frames before next replay
  dsimp only at held sourceEq
  rw [← sourceEq] at held
  have facts := record_tag_of_observed_map
    ((simulateQ (randomKnownReduction decode crypto)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((((Records.beaconRecords reserve frameDecode query).run (entered, attempts)).run frames).run before))).run (next, replay))
    (Prod.map
      (Prod.map (Prod.map (Prod.map (recordOwnerReplyViewAt keep
        (recordBeaconArguments (source := source) kdf world direction position frameDecode query
          (entered, attempts) (slotView direction position before)) query) id) id) (slotView direction position))
      (Prod.map id (Prod.map id (receiveView keep))))
    (fun actual => (recordPhysicalOwners (source := source) actual.1.2, recordBeaconInitialClass actual.1.1.1.2))
    (recordPhysicalOwners (source := source) (slotView direction position before), recordBeaconInitialClass (entered, attempts))
    held observed
  exact record_slot_publication_of_joint_tag direction position owner entered attempts
    result.1.1.1.2 result.1.1.2 before result.1.2 selected (congrArg Prod.fst facts) (congrArg Prod.snd facts)

/-- ONE actual supported result of the original stamped compiler supplies the literal publication view equation internally; selected is the local physical admission branch. -/
theorem record_beacon_supported_compiled_publication_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frameDecode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (owner : Nat) (entered : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase Kernel)
    (attempts : Nat) (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))
    (selected : before.1.1.server.world.world.owners[owner]? = some entered) :
    ∀ result ∈ support ((simulateQ (stampedKnownReduction stamp decode crypto)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((((Records.beaconRecords reserve frameDecode query).run (entered, attempts)).run frames).run before))).run (next, replay)),
      slotView direction position (Records.publishBeaconRecord owner result.1.1.1.2 result.1.1.2 result.1.2) =
        publishViewedBeaconRecord (source := source) owner result.1.1.1.2 result.1.1.2
          (slotView direction position result.1.2) := by
  intro result observed
  have held := record_beacon_compiled_stamped_joint_physical_owners_initial_tag keep stamp respects direction position fits decode crypto kdf world stop
    reserve frameDecode query (entered, attempts) frames before next replay
  have sourceEq := record_beacon_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop
    reserve frameDecode query (entered, attempts) frames before next replay
  dsimp only at held sourceEq
  rw [← sourceEq] at held
  have facts := record_tag_of_observed_map
    ((simulateQ (stampedKnownReduction stamp decode crypto)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((((Records.beaconRecords reserve frameDecode query).run (entered, attempts)).run frames).run before))).run (next, replay))
    (Prod.map
      (Prod.map (Prod.map (Prod.map (recordOwnerReplyViewAt keep
        (recordBeaconArguments (source := source) kdf world direction position frameDecode query
          (entered, attempts) (slotView direction position before)) query) id) id) (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))))
    (fun actual => (recordPhysicalOwners (source := source) actual.1.2, recordBeaconInitialClass actual.1.1.1.2))
    (recordPhysicalOwners (source := source) (slotView direction position before), recordBeaconInitialClass (entered, attempts))
    held observed
  exact record_slot_publication_of_joint_tag direction position owner entered attempts
    result.1.1.1.2 result.1.1.2 before result.1.2 selected (congrArg Prod.fst facts) (congrArg Prod.snd facts)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_map_congr_at_support' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_map_congr_at_support
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_tag_of_observed_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_tag_of_observed_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_slot_publication_of_joint_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_slot_publication_of_joint_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_supported_compiled_publication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_supported_compiled_publication
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_supported_compiled_publication_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_supported_compiled_publication_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_map_congr_at_support includes [
  OracleComp.bind_congr_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_tag_of_observed_map includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_tag_at_support,
  OracleComp.support_freeM_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_slot_publication_of_joint_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_publishBeaconRecord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_phase_class_lookup_set]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_supported_compiled_publication includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_tag_of_observed_map,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_slot_publication_of_joint_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_joint_physical_owners_initial_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_supported_compiled_publication_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_tag_of_observed_map,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_slot_publication_of_joint_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_stamped_joint_physical_owners_initial_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
