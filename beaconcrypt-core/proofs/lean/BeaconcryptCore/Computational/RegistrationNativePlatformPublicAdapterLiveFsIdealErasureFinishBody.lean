-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureFinishFlow

/-! The complete original Finish body retains its actual single preparation/driver prefix and compiles only the proved post suffix. Its current/saved/input-index address is supplied internally on the same supported prefix results. This is an intermediate body law, not yet a factorization of the retained raw prefix or the final W1/P projection. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
/-- The physical address selected by the original entering owner index; its total fallback is used only on original refusal branches. -/
def finishOwnerAddress (index : Nat) (owners : RegistrationNativeBeaconFrontend.State source) : Nat :=
  ((owners[index]?).map (fun owner => owner.worldOwner)).getD 0

/-- Partial body compilation retains the actual original prefix once and replaces only its checked post suffix; raw prefix factorization remains owed. -/
noncomputable def finishPostBody {Kept S ES I : Type} {base : OracleSpec I} (keep : Pqxdh.Bytes → Kept)
    (handler : QueryImpl ServiceSpec (StateT S ProbComp))
    (erasedHandler : QueryImpl (ErasedKnownSpec Kept) (StateT ES ProbComp)) (stateView : S → ES)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (replay : S) :
    ProbComp ((((RustM (Option (Pqxdh.Bytes ⊕ Nat)) × List (OwnerViewType n source P)) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × SlotViewType n source P KemSK)) × ES) := do
  let prepared ← (simulateQ handler ((((prepare setup index packet).run owners).run environment).run before)).run replay
  match prepared.1.1.1.1 with
  | .finished reply => pure (projectFinishPhysical direction position (finishOwnerAddress index owners)
      (((reply, prepared.1.1.1.2), prepared.1.1.2), prepared.1.2), stateView prepared.2)
  | .authenticated saved oneTime authenticated => do
      let agreement ← (simulateQ handler ((((simulateQ
        (beaconDriver setup selected pairs publicKey challenge exposed saved oneTime rootIndex)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run
          prepared.1.1.1.2).run prepared.1.1.2).run prepared.1.2)).run prepared.2
      (simulateQ erasedHandler (erasedInitialPost (source := source) keep setup.source world direction position index saved.worldOwner
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion agreement.1.1.1.1)
        (projectedOwners direction position agreement.1.2.2.1.1 agreement.1.1.1.2) agreement.1.1.2
        (agreement.1.2.1, slotView direction position agreement.1.2.2))).run (stateView agreement.2)

/-- The ENTIRE actual body internally discharges its post address conditions on the SAME prepare/driver results; its original raw prefix remains explicit. -/
theorem finish_body_post_compiled {Kept I : Type} {base : OracleSpec I} (keep : Pqxdh.Bytes → Kept)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position rootIndex index : Nat) (fits : Fits keep direction position)
    (packet : Option registration.ResponsePacket) (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (projectFinishPhysical direction position (finishOwnerAddress index owners)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells setup.source world stop direction position)
          ((((body setup selected pairs publicKey challenge exposed rootIndex index packet).run owners).run environment).run before))).run (next, replay) =
      finishPostBody (source := source) keep
        ((randomKnownReduction decode crypto) ∘ₛ (evaluateCells setup.source world stop direction position))
        (erasedKnownReduction keep decode crypto) (Prod.map id (Prod.map id (receiveView keep)))
        setup selected pairs publicKey challenge exposed world direction position rootIndex index packet owners environment before (next, replay) := by
  rw [finish_body_actual, ← QueryImpl.simulateQ_compose]
  simp only [finishPostBody, StateT.run_bind, simulateQ_bind, map_bind]
  apply bind_congr_of_forall_mem_support
  intro prepared preparedSupport
  cases preparedReply : prepared.1.1.1.1 with
  | finished reply =>
    simp only [StateT.run_pure, simulateQ_pure, map_pure, finish_prod_map_eta]
  | authenticated saved oneTime authenticated =>
    simp only [StateT.run_bind, simulateQ_bind, map_bind]
    apply bind_congr_of_forall_mem_support
    intro agreement agreementSupport
    obtain ⟨current, found, address⟩ := finish_flow_address
      ((randomKnownReduction decode crypto) ∘ₛ (evaluateCells setup.source world stop direction position))
      (next, replay) setup selected pairs publicKey challenge exposed rootIndex index packet owners environment before
      prepared saved oneTime authenticated preparedSupport preparedReply
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated) agreement agreementSupport
    have inputSaved := finish_prepare_handler_saved
      ((randomKnownReduction decode crypto) ∘ₛ (evaluateCells setup.source world stop direction position))
      (next, replay) setup index packet owners environment before prepared saved oneTime authenticated preparedSupport preparedReply
    have physical : finishOwnerAddress index owners = saved.worldOwner := by
      simp only [finishOwnerAddress, inputSaved, Option.map_some, Option.getD_some]
    rw [physical]
    simpa only [QueryImpl.simulateQ_compose, finish_prod_map_eta, id_eq] using
      post_compiled_view keep decode crypto setup.source world stop direction position index fits saved current
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion agreement.1.1.1.1)
        agreement.1.1.1.2 found address agreement.1.1.2 agreement.1.2 agreement.2.1 agreement.2.2

/-- The ENTIRE actual body internally discharges its post address conditions on the SAME prepare/driver results; its original raw prefix remains explicit. -/
theorem finish_body_post_compiled_stamped {Kept C I : Type} {base : OracleSpec I} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position rootIndex index : Nat) (fits : Fits keep direction position)
    (packet : Option registration.ResponsePacket) (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (projectFinishPhysical direction position (finishOwnerAddress index owners)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells setup.source world stop direction position)
          ((((body setup selected pairs publicKey challenge exposed rootIndex index packet).run owners).run environment).run before))).run (next, replay) =
      finishPostBody (source := source) keep
        ((stampedKnownReduction stamp decode crypto) ∘ₛ (evaluateCells setup.source world stop direction position))
        (erasedStampedKnownReduction keep stamp decode crypto) (Prod.map id (Prod.map id (Prod.map id (receiveView keep))))
        setup selected pairs publicKey challenge exposed world direction position rootIndex index packet owners environment before (next, replay) := by
  rw [finish_body_actual, ← QueryImpl.simulateQ_compose]
  simp only [finishPostBody, StateT.run_bind, simulateQ_bind, map_bind]
  apply bind_congr_of_forall_mem_support
  intro prepared preparedSupport
  cases preparedReply : prepared.1.1.1.1 with
  | finished reply =>
    simp only [StateT.run_pure, simulateQ_pure, map_pure, finish_prod_map_eta]
  | authenticated saved oneTime authenticated =>
    simp only [StateT.run_bind, simulateQ_bind, map_bind]
    apply bind_congr_of_forall_mem_support
    intro agreement agreementSupport
    obtain ⟨current, found, address⟩ := finish_flow_address
      ((stampedKnownReduction stamp decode crypto) ∘ₛ (evaluateCells setup.source world stop direction position))
      (next, replay) setup selected pairs publicKey challenge exposed rootIndex index packet owners environment before
      prepared saved oneTime authenticated preparedSupport preparedReply
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated) agreement agreementSupport
    have inputSaved := finish_prepare_handler_saved
      ((stampedKnownReduction stamp decode crypto) ∘ₛ (evaluateCells setup.source world stop direction position))
      (next, replay) setup index packet owners environment before prepared saved oneTime authenticated preparedSupport preparedReply
    have physical : finishOwnerAddress index owners = saved.worldOwner := by
      simp only [finishOwnerAddress, inputSaved, Option.map_some, Option.getD_some]
    rw [physical]
    simpa only [QueryImpl.simulateQ_compose, finish_prod_map_eta, id_eq] using
      post_compiled_stamped_view keep stamp respects decode crypto setup.source world stop direction position index fits saved current
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion agreement.1.1.1.1)
        agreement.1.1.1.2 found address agreement.1.1.2 agreement.1.2 agreement.2.1 agreement.2.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishOwnerAddress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishOwnerAddress
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishPostBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishPostBody
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_body_post_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_body_post_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_body_post_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_body_post_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_body_post_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_flow_address,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_handler_saved,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.post_compiled_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_body_post_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_flow_address,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_handler_saved,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.post_compiled_stamped_view]
