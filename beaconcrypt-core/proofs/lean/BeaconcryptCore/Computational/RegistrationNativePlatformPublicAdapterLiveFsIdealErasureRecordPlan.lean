-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordPublication
/-! The original fixed-world directional KDF callback determines its actual reply, including every lineage index and complete known material. This exact computation supplies receive preparation internally; no plaintext metadata, guessed index classification or caller execution certificate is used. -/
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
open PqxdhOrderedChainHybrids
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The literal original directional step after its fixed-world cell reply, retaining all original chain and slot constructors. -/
noncomputable def recordPureStep (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) : ChainH → ChainH × Slot
  | (lineage, .known chain) =>
    let output := PqxdhJointKdf.productionStream kdf.crypto
      (RawCtxSelectedParentPrivatePatch.targetAddress (RawCtxSelectedQueryTrace.rootVector chain))
    ((lineage, .known (RawCtxFreshChainCut.concreteChain (nextChain output))),
      .known (RawCtxFreshChainCut.concreteMaterial (material output)))
  | (lineage, .lineage index) =>
    ((lineage, .lineage (index + 1)), slotAt kdf world direction position lineage index)

/-- The SAME actual cell step is exactly its original fixed-world reply; no uniform query or known CTX callback is added or removed. -/
theorem record_pure_step (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : Direction → Nat) (direction : Direction) (position : Nat) (chain : ChainH) :
    simulateQ (evaluateCells kdf world stop direction position)
      (simulateQ cellQueries (step chain)) = pure (recordPureStep kdf world direction position chain) := by
  have known (address : PqxdhJointKdf.JointKdfAddress) :
      cellSource kdf world stop direction position (.known address) =
        pure (PqxdhJointKdf.productionStream kdf.crypto address) := by
    change simulateQ Known.coin (pure (PqxdhJointKdf.productionStream kdf.crypto address) : ProbComp _) = _
    exact simulateQ_pure _ _
  have fixedStep (lineage : Direction) (index : Nat) :
      cellSource kdf world stop direction position (.step lineage index) =
        pure (slotAt kdf world direction position lineage index) := by
    change simulateQ Known.coin (pure (slotAt kdf world direction position lineage index) : ProbComp Slot) = _
    exact simulateQ_pure _ _
  rcases chain with ⟨lineage, chain⟩
  cases chain with
  | known chain =>
    simp only [step, recordPureStep, simulateQ_bind, simulateQ_pure, simulateQ_query,
      OracleSpec.query, OracleQuery.input_mk, OracleQuery.cont_mk, cellQueries,
      evaluateCells, QueryImpl.add, known, id_map]
    change (do
      let output ← (id <$> pure (PqxdhJointKdf.productionStream kdf.crypto
        (RawCtxSelectedParentPrivatePatch.targetAddress (RawCtxSelectedQueryTrace.rootVector chain))) :
        OracleComp Known.Spec PqxdhFullSecretInputKdf.FullOutput)
      pure (((lineage, .known (RawCtxFreshChainCut.concreteChain (nextChain output))) : ChainH),
        Slot.known (RawCtxFreshChainCut.concreteMaterial (material output)))) = _
    simp only [id_map, pure_bind]
  | lineage index =>
    simp only [step, recordPureStep, simulateQ_bind, simulateQ_pure, simulateQ_query,
      OracleSpec.query, OracleQuery.input_mk, OracleQuery.cont_mk, cellQueries,
      evaluateCells, QueryImpl.add, fixedStep, id_map]
    change (do
      let value ← (id <$> pure (slotAt kdf world direction position lineage index) : OracleComp Known.Spec Slot)
      pure (((lineage, .lineage (index + 1)) : ChainH), value)) = _
    simp only [id_map, pure_bind]

/-- The literal original native charge remains attached to that SAME derived chain and slot reply. -/
theorem record_erased_derive_exact (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : Direction → Nat) (direction : Direction) (position : Nat) (chain : ChainH)
    (before : SlotViewType n source P KemSK) :
    simulateQ (evaluateCells kdf world stop direction position)
      ((erasedRecordDerive chain).run before) =
      pure (recordPureStep kdf world direction position chain, recordKdfViewedState before) := by
  change simulateQ (evaluateCells kdf world stop direction position)
    ((fun result => (result, recordKdfViewedState before)) <$> simulateQ cellQueries (step chain)) = _
  rw [simulateQ_map, record_pure_step, map_pure]

/-- The original finite preparation is computed from its real fixed-world step and every actual native charge, without guessing its pending material. -/
noncomputable def recordPreparedState (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat)
    (effect : RawCtxChainReceive.Effect ChainH ChainH Slot RawCtxWholeOwner.OpenContext)
    (before : SlotViewType n source P KemSK) :
    (Kernel ⊕ Opening ChainH ChainH Slot RawCtxWholeOwner.OpenContext) × SlotViewType n source P KemSK :=
  match effect with
  | .rejected entry _ => (.inl entry, before)
  | .openRequested pending => (.inr pending, before)
  | .kdfRequested pending => recordPreparedState kdf world direction position
      (RawCtxChainReceive.normalResume pending (recordPureStep kdf world direction position pending.request))
      (recordKdfViewedState before)
termination_by RawCtxChainReceive.effectRank effect
decreasing_by exact RawCtxChainReceive.normalResume_rank _ _

/-- The SAME actual entire preparation reaches exactly its internally computed stage and complete charged local state. -/
theorem record_prepared_state_exact (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : Direction → Nat) (direction : Direction) (position : Nat)
    (effect : RawCtxChainReceive.Effect ChainH ChainH Slot RawCtxWholeOwner.OpenContext)
    (before : SlotViewType n source P KemSK) :
    simulateQ (evaluateCells kdf world stop direction position)
      ((simulateQ (erasedRecordDerive (source := source)) (recordReceivePrepare effect)).run before) =
      pure (recordPreparedState kdf world direction position effect before) := by
  cases effect with
  | rejected entry context =>
    simp only [recordReceivePrepare, recordPreparedState, simulateQ_pure, StateT.run_pure]
  | openRequested pending =>
    simp only [recordReceivePrepare, recordPreparedState, simulateQ_pure, StateT.run_pure]
  | kdfRequested pending =>
    simp only [recordReceivePrepare, recordPreparedState, simulateQ_bind, simulateQ_query,
      OracleSpec.query, OracleQuery.input_mk, OracleQuery.cont_mk, id_map, StateT.run_bind]
    rw [record_erased_derive_exact, pure_bind]
    exact record_prepared_state_exact kdf world stop direction position
      (RawCtxChainReceive.normalResume pending (recordPureStep kdf world direction position pending.request))
      (recordKdfViewedState before)
termination_by RawCtxChainReceive.effectRank effect
decreasing_by exact RawCtxChainReceive.normalResume_rank _ _

/-- The SAME actual preparation fixes its exact reached stage/full charged state while preserving the original counter and replay state. -/
theorem record_prepared_compiled_exact {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (effect : RawCtxChainReceive.Effect ChainH ChainH Slot RawCtxWholeOwner.OpenContext)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((simulateQ Records.derive (recordReceivePrepare effect)).run before))).run (next, replay) =
      pure (recordPreparedState (source := source) kdf world direction position effect (slotView direction position before),
        (next, replay.1, receiveView keep replay.2)) := by
  have law := record_receive_prepare_compiled keep direction position fits decode crypto kdf world stop effect before next replay
  simpa only [record_prepared_state_exact, simulateQ_pure, StateT.run_pure] using law

/-- The exact actual preparation also preserves the approved stamp, BOTH counters and full replay state without a caller classifier promise. -/
theorem record_prepared_compiled_exact_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (effect : RawCtxChainReceive.Effect ChainH ChainH Slot RawCtxWholeOwner.OpenContext)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((simulateQ Records.derive (recordReceivePrepare effect)).run before))).run (next, replay) =
      pure (recordPreparedState (source := source) kdf world direction position effect (slotView direction position before),
        (next, replay.1, replay.2.1, receiveView keep replay.2.2)) := by
  have law := record_receive_prepare_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop effect before next replay
  simpa only [record_prepared_state_exact, simulateQ_pure, StateT.run_pure] using law

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPureStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPureStep
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_pure_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_pure_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_derive_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_derive_exact
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPreparedState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPreparedState
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_state_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_state_exact
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_compiled_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_compiled_exact
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_compiled_exact_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_compiled_exact_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_derive_exact includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_pure_step]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_state_exact includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_derive_exact]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_compiled_exact includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_prepare_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_state_exact]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_compiled_exact_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_prepare_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_state_exact]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
