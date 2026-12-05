-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasurePrefixRun

/-! Compose the original complete prepare/driver prefix and original initial-opening post from their same reached results. The canonical body takes only entering kept locals and the original erased compiler state, retaining every failure, charge, observation and counter. -/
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

/-- The original entering index selects the same retained physical owner address. -/
def finishViewedOwnerAddress (index : Nat) (owners : List (OwnerViewType n source P)) : Nat :=
  ((owners[index]?).map (fun owner => owner.2.2.2.2.2.2.1)).getD 0

/-- The physical address does not depend on an erased application suffix. -/
theorem finish_owner_address_view (direction : Direction) (position index : Nat)
    (before : Native n source P) (owners : RegistrationNativeBeaconFrontend.State source) :
    finishViewedOwnerAddress index (projectedOwners direction position before owners) = finishOwnerAddress index owners := by
  simp only [finishViewedOwnerAddress, finishOwnerAddress, projectedOwners, List.getElem?_map, Option.map_map]
  rfl

/-- The returned application is classified from this SAME reached retained physical table. -/
def finishViewedPhysical (direction : Direction) (position owner : Nat)
    (result : ((RustM (Option Pqxdh.Bytes) × List (OwnerViewType n source P)) × Env) ×
      ObservedViewType n source P KemSK) :=
  let erase := if initialSite direction position then
    physicalInitialLineage (n := n) result.2.2.1.1.1.world.world.owners owner else false
  (((finishReplyView erase result.1.1.1, result.1.1.2), result.1.2), result.2)

/-- The physical output map factors through the actual reached local projection without an opening witness. -/
theorem finish_physical_view (direction : Direction) (position owner : Nat)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)) :
    projectFinishPhysical direction position owner result =
      finishViewedPhysical direction position owner (projectFinishLocals direction position result) := rfl

/-- The complete body executes the same prepare, saved-owner driver and post once, from entering kept data. -/
noncomputable def erasedFinishBody {Kept S I : Type} {base : OracleSpec I} (keep : Pqxdh.Bytes → Kept)
    (handler : QueryImpl (ErasedKnownSpec Kept) (StateT S ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (owners : List (OwnerViewType n source P)) (environment : Env)
    (before : ObservedViewType n source P KemSK) (replay : S) := do
  let prepared ← (simulateQ handler (simulateQ (retainedKnownQuery keep)
    (simulateQ (evaluateCells setup.source world stop direction position)
      ((((erasedFinishPrepare setup index packet).run owners).run environment).run before)))).run replay
  match prepared.1.1.1.1 with
  | .finished reply => pure (finishViewedPhysical direction position (finishViewedOwnerAddress index owners)
      (((reply, prepared.1.1.1.2), prepared.1.1.2), prepared.1.2), prepared.2)
  | .authenticated saved oneTime authenticated => do
      let agreement ← (simulateQ handler (simulateQ (retainedKnownQuery keep)
        (simulateQ (evaluateCells setup.source world stop direction position)
          ((((simulateQ (erasedFinishDriver setup selected pairs publicKey challenge exposed saved oneTime rootIndex)
            (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run
              prepared.1.1.1.2).run prepared.1.1.2).run prepared.1.2)))).run prepared.2
      (simulateQ handler (erasedInitialPost (source := source) keep setup.source world direction position index saved.worldOwner
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion agreement.1.1.1.1)
        agreement.1.1.1.2 agreement.1.1.2 agreement.1.2)).run agreement.2

/-- The ENTIRE actual body factors through entering kept locals and original lower state, with no raw prefix retained. -/
theorem finish_body_compiled {Kept I : Type} {base : OracleSpec I} (keep : Pqxdh.Bytes → Kept)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position rootIndex index : Nat) (fits : Fits keep direction position)
    (packet : Option registration.ResponsePacket) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (projectFinishPhysical direction position (finishOwnerAddress index owners))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells setup.source world stop direction position)
          ((((body setup selected pairs publicKey challenge exposed rootIndex index packet).run owners).run environment).run before))).run (next, replay) =
    erasedFinishBody (source := source) keep (erasedKnownReduction keep decode crypto)
      setup selected pairs publicKey challenge exposed world stop direction position rootIndex index packet
      (projectedOwners direction position before.2.1.1 owners) environment (before.1, slotView direction position before.2)
      (next, replay.1, receiveView keep replay.2) := by
  rw [finish_body_post_compiled keep decode crypto setup selected pairs publicKey challenge exposed world stop
    direction position rootIndex index fits packet owners environment before next replay]
  unfold finishPostBody erasedFinishBody
  simp only [QueryImpl.simulateQ_compose]
  rw [← finish_prepare_compiled keep decode crypto setup world stop direction position index fits packet owners environment before next replay]
  simp only [bind_map_left, finish_prod_map_eta, id_eq]
  apply bind_congr_of_forall_mem_support
  intro prepared supported
  dsimp only [projectFinishLocals]
  cases reply : prepared.1.1.1.1 with
  | finished value =>
      rw [finish_owner_address_view]
      rfl
  | authenticated saved oneTime authenticated =>
      dsimp only
      rw [← finish_driver_compiled keep decode crypto setup selected pairs publicKey challenge exposed world stop saved oneTime rootIndex
        direction position fits (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)
        prepared.1.1.1.2 prepared.1.1.2 prepared.1.2 prepared.2.1 prepared.2.2]
      simp only [bind_map_left, finish_prod_map_eta, id_eq]
      apply bind_congr_of_forall_mem_support
      intro agreement reached
      rfl

/-- The ENTIRE actual body factors through entering kept locals and original lower state, with no raw prefix retained. -/
theorem finish_body_compiled_stamped {Kept C I : Type} {base : OracleSpec I} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position rootIndex index : Nat) (fits : Fits keep direction position)
    (packet : Option registration.ResponsePacket) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (projectFinishPhysical direction position (finishOwnerAddress index owners))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells setup.source world stop direction position)
          ((((body setup selected pairs publicKey challenge exposed rootIndex index packet).run owners).run environment).run before))).run (next, replay) =
    erasedFinishBody (source := source) keep (erasedStampedKnownReduction keep stamp decode crypto)
      setup selected pairs publicKey challenge exposed world stop direction position rootIndex index packet
      (projectedOwners direction position before.2.1.1 owners) environment (before.1, slotView direction position before.2)
      (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  rw [finish_body_post_compiled_stamped keep stamp respects decode crypto setup selected pairs publicKey challenge exposed world stop
    direction position rootIndex index fits packet owners environment before next replay]
  unfold finishPostBody erasedFinishBody
  simp only [QueryImpl.simulateQ_compose]
  rw [← finish_prepare_compiled_stamped keep stamp respects decode crypto setup world stop direction position index fits packet owners environment before next replay]
  simp only [bind_map_left, finish_prod_map_eta, id_eq]
  apply bind_congr_of_forall_mem_support
  intro prepared supported
  dsimp only [projectFinishLocals]
  cases reply : prepared.1.1.1.1 with
  | finished value =>
      rw [finish_owner_address_view]
      rfl
  | authenticated saved oneTime authenticated =>
      dsimp only
      rw [← finish_driver_compiled_stamped keep stamp respects decode crypto setup selected pairs publicKey challenge exposed world stop saved oneTime rootIndex
        direction position fits (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)
        prepared.1.1.1.2 prepared.1.1.2 prepared.1.2 prepared.2.1 prepared.2.2]
      simp only [bind_map_left, finish_prod_map_eta, id_eq]
      apply bind_congr_of_forall_mem_support
      intro agreement reached
      rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishViewedOwnerAddress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishViewedOwnerAddress
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_owner_address_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_owner_address_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishViewedPhysical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishViewedPhysical
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_physical_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_physical_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishBody
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_body_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_body_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_body_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_body_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_body_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_body_post_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_body_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_body_post_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_compiled_stamped]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishViewedPhysical includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.physicalInitialLineage,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishReplyView]
