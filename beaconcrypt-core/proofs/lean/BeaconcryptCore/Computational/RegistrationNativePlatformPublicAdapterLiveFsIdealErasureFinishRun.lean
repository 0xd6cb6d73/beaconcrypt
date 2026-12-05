-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureBodyRun

/-! Lift the complete original Finish body through its actual reached-state merge and observed callback. Every mask, detached local, observation and lower counter comes from the same original run. The current local projection still retains the raw Native server and environment. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface PqxdhKemIndCca
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual rejoin preserves its same reached physical table and therefore its application classifier. -/
theorem finish_erase_rejoin (direction : Direction) (position owner : Nat)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env) (before : State n source P KemSK) :
    finishPhysicalErase direction position owner (rejoin owners environment before) =
      finishPhysicalErase direction position owner before := rfl

/-- Project the actual observed reply using its own reached physical table, retaining observations and the complete local Word view. -/
def projectObservedFinish (direction : Direction) (position owner : Nat)
    (result : RustM (Option Pqxdh.Bytes) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)) :=
  (finishReplyView (finishPhysicalErase direction position owner result.2.2) result.1,
    (result.2.1, slotView direction position result.2.2))

/-- Commit the same returned kept owners and environment over the same reached kept Word. -/
def finishRejoinViewed
    (result : ((RustM (Option (Pqxdh.Bytes ⊕ Nat)) × List (OwnerViewType n source P)) × Env) ×
      ObservedViewType n source P KemSK) :=
  (result.1.1.1, (result.2.1, erasedRejoin (source := source) result.1.1.2 result.1.2 result.2.2))

/-- Reply classification and the original reached-state commit factor through one same body result. -/
theorem finish_observed_project (direction : Direction) (position owner : Nat)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)) :
    projectObservedFinish direction position owner
      (result.1.1.1, (result.2.1, rejoin result.1.1.2 result.1.2 result.2.2)) =
      finishRejoinViewed (projectFinishPhysical direction position owner result) := by
  unfold projectObservedFinish finishRejoinViewed projectFinishPhysical projectFinishApplication projectFinishLocals
  rw [finish_erase_rejoin, rejoin_view]

/-- The actual observed wrapper starts with the original current mask and commits the same full body result once. -/
noncomputable def erasedObservedFinish {Kept S I : Type} {base : OracleSpec I} (keep : Pqxdh.Bytes → Kept)
    (handler : QueryImpl (ErasedKnownSpec Kept) (StateT S ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : ObservedViewType n source P KemSK) (replay : S) :=
  let started := (before.1, maskViewedSlot (source := source) before.2)
  Prod.map (finishRejoinViewed (source := source)) id <$>
    erasedFinishBody keep handler setup selected pairs publicKey challenge exposed world stop direction position rootIndex index packet
      started.2.1.1.2.1 (envPart started.2.1.1.1.world) started replay

/-- The complete original observed Finish factors through entering kept state and the original random compiler, without a body or frame certificate. -/
theorem finish_observed_compiled {Kept I : Type} {base : OracleSpec I} (keep : Pqxdh.Bytes → Kept)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position rootIndex index : Nat) (fits : Fits keep direction position)
    (packet : Option registration.ResponsePacket)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (projectObservedFinish direction position (finishOwnerAddress index before.2.1.1.beacons))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells setup.source world stop direction position)
          ((observed setup selected pairs publicKey challenge exposed rootIndex index packet).run before))).run (next, replay) =
    erasedObservedFinish (source := source) keep (erasedKnownReduction keep decode crypto)
      setup selected pairs publicKey challenge exposed world stop direction position rootIndex index packet
      (before.1, slotView direction position before.2) (next, replay.1, receiveView keep replay.2) := by
  rw [observed_run]
  simp only [simulateQ_map, StateT.run_map]
  have actual := finish_body_compiled keep decode crypto setup selected pairs publicKey challenge exposed world stop
    direction position rootIndex index fits packet (maskNative before.2.1.1).beacons
    (envPart (maskNative before.2.1.1).server.world) (before.1, maskCurrentSlotState before.2) next replay
  have mapped := congrArg (fun work => Prod.map (finishRejoinViewed (source := source)) id <$> work) actual
  simp only [erasedObservedFinish, Functor.map_map, finish_prod_map_eta, id_eq,
    finish_observed_project, slotView_mask_current] at mapped ⊢
  convert mapped using 1 <;> rfl

/-- The complete original observed Finish factors through entering kept state and the original random compiler, without a body or frame certificate. -/
theorem finish_observed_compiled_stamped {Kept C I : Type} {base : OracleSpec I} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position rootIndex index : Nat) (fits : Fits keep direction position)
    (packet : Option registration.ResponsePacket)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (projectObservedFinish direction position (finishOwnerAddress index before.2.1.1.beacons))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells setup.source world stop direction position)
          ((observed setup selected pairs publicKey challenge exposed rootIndex index packet).run before))).run (next, replay) =
    erasedObservedFinish (source := source) keep (erasedStampedKnownReduction keep stamp decode crypto)
      setup selected pairs publicKey challenge exposed world stop direction position rootIndex index packet
      (before.1, slotView direction position before.2) (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  rw [observed_run]
  simp only [simulateQ_map, StateT.run_map]
  have actual := finish_body_compiled_stamped keep stamp respects decode crypto setup selected pairs publicKey challenge exposed world stop
    direction position rootIndex index fits packet (maskNative before.2.1.1).beacons
    (envPart (maskNative before.2.1.1).server.world) (before.1, maskCurrentSlotState before.2) next replay
  have mapped := congrArg (fun work => Prod.map (finishRejoinViewed (source := source)) id <$> work) actual
  simp only [erasedObservedFinish, Functor.map_map, finish_prod_map_eta, id_eq,
    finish_observed_project, slotView_mask_current] at mapped ⊢
  convert mapped using 1 <;> rfl

/-- The actual public Finish return carries its original per-call observations beside its mapped application. -/
def projectFinishRun (direction : Direction) (position owner : Nat)
    (result : (RustM (Option Pqxdh.Bytes) × List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)) ×
      State n source P KemSK) :=
  ((finishReplyView (finishPhysicalErase direction position owner result.2) result.1.1, result.1.2),
    slotView direction position result.2)

/-- The kept public Finish wrapper returns the same observations and reached kept Word after exactly one original body execution. -/
noncomputable def erasedFinish {Kept S I : Type} {base : OracleSpec I} (keep : Pqxdh.Bytes → Kept)
    (handler : QueryImpl (ErasedKnownSpec Kept) (StateT S ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : SlotViewType n source P KemSK) (replay : S) :=
  Prod.map (fun result => ((result.1, result.2.1), result.2.2)) id <$>
    erasedObservedFinish keep handler setup selected pairs publicKey challenge exposed world stop direction position rootIndex index packet
      ([], before) replay

/-- The entire original public Finish callback factors through its entering kept state under the same random compiler. -/
theorem finish_compiled {Kept I : Type} {base : OracleSpec I} (keep : Pqxdh.Bytes → Kept)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position rootIndex index : Nat) (fits : Fits keep direction position)
    (packet : Option registration.ResponsePacket) (before : State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (projectFinishRun direction position (finishOwnerAddress index before.1.1.beacons))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells setup.source world stop direction position)
          ((finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before))).run (next, replay) =
    erasedFinish (source := source) keep (erasedKnownReduction keep decode crypto)
      setup selected pairs publicKey challenge exposed world stop direction position rootIndex index packet
      (slotView direction position before) (next, replay.1, receiveView keep replay.2) := by
  rw [finish_run]
  simp only [simulateQ_map, StateT.run_map]
  have actual := finish_observed_compiled keep decode crypto setup selected pairs publicKey challenge exposed world stop
    direction position rootIndex index fits packet ([], before) next replay
  have mapped := congrArg (fun work => Prod.map (fun result => ((result.1, result.2.1), result.2.2)) id <$> work) actual
  simp only [erasedFinish, Functor.map_map, finish_prod_map_eta, id_eq, projectFinishRun, projectObservedFinish] at mapped ⊢
  convert mapped using 1

/-- The entire original public Finish callback factors through its entering kept state under the same random compiler. -/
theorem finish_compiled_stamped {Kept C I : Type} {base : OracleSpec I} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position rootIndex index : Nat) (fits : Fits keep direction position)
    (packet : Option registration.ResponsePacket) (before : State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (projectFinishRun direction position (finishOwnerAddress index before.1.1.beacons))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells setup.source world stop direction position)
          ((finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before))).run (next, replay) =
    erasedFinish (source := source) keep (erasedStampedKnownReduction keep stamp decode crypto)
      setup selected pairs publicKey challenge exposed world stop direction position rootIndex index packet
      (slotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  rw [finish_run]
  simp only [simulateQ_map, StateT.run_map]
  have actual := finish_observed_compiled_stamped keep stamp respects decode crypto setup selected pairs publicKey challenge exposed world stop
    direction position rootIndex index fits packet ([], before) next replay
  have mapped := congrArg (fun work => Prod.map (fun result => ((result.1, result.2.1), result.2.2)) id <$> work) actual
  simp only [erasedFinish, Functor.map_map, finish_prod_map_eta, id_eq, projectFinishRun, projectObservedFinish] at mapped ⊢
  convert mapped using 1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erase_rejoin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erase_rejoin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectObservedFinish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectObservedFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishRejoinViewed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishRejoinViewed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_observed_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_observed_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedObservedFinish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedObservedFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_observed_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_observed_compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_observed_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_observed_compiled_stamped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectFinishRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectFinishRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_observed_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_observed_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_observed_project includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_erase_rejoin,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.rejoin_view]
