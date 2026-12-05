-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsCallbacks
/-! The complete owner record controller retains its original parsing, public frame guards, adaptive send and receive continuations, and both backend state layers under production evaluation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
variable {P : Type}
private theorem mapped_source {A B : Type} (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (f : A → B)
    (left : StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) (OracleComp CellSpec)) A)
    (right : StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) ProbComp) A)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames)
    (same : simulateQ (CellService.worldZero source root) ((left.run primitive).run previous) = ((right.run primitive).run previous)) :
    simulateQ (CellService.worldZero source root) (((f <$> left).run primitive).run previous) = (((f <$> right).run primitive).run previous) := by
  simp only [StateT.run_map, simulateQ_map]
  rw [same]

/-- Every owner send or receive branch interprets through the same actual callbacks and poststates. -/
theorem owner_source {I KemSK E Reader Response Metadata : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : PqxdhSecretInputKdf.RootOutput)
    (sender : U64) (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RawCtxChainOwner.State KernelH Metadata)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (CellService.worldZero setup.source root)
      ((((RawCtxChainOwner.ownerImpl (callsH cellH
        (nativeBackendH setup codec reserve)) sender decode query).run before).run primitive).run previous) =
    ((((RawCtxChainOwner.ownerImpl (callsH
      (productionCell setup.source root)
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)) sender decode query).run before).run primitive).run previous) := by
  cases query with
  | inl plaintext =>
    simp only [RawCtxChainOwner.ownerImpl, RawCtxChainOwner.sendOwner, StateT.run,
      callsH]
    by_cases empty : plaintext.isEmpty = true
    · simp only [empty, ite_true]
      change simulateQ (CellService.worldZero setup.source root) (pure (((none, before), primitive), previous)) = _
      simp only [simulateQ_pure]
      rfl
    · simp only [empty, Bool.false_eq_true, ite_false, bind_pure_comp]
      let work := RawCtxChainSend.execute (Output := RawCtxSourceSend.Encrypted) before.kernel (⟨plaintext, before.expectedSender, sender, before.associatedData⟩ : RawCtxSourceSend.SealContext)
      let left := simulateQ (sendLabelsH cellH (nativeBackendH setup codec reserve)) work
      let right := simulateQ (sendLabelsH
        (productionCell setup.source root)
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)) work
      let f := fun result : KernelH × Option RawCtxSourceSend.Encrypted =>
        (result.2, {before with kernel := result.1})
      change simulateQ (CellService.worldZero setup.source root) (((f <$> left).run primitive).run previous) = (((f <$> right).run primitive).run previous)
      exact mapped_source setup.source root f left right primitive previous (sendProgram_source setup codec reserve root work primitive previous)
  | inr raw =>
    simp only [RawCtxChainOwner.ownerImpl, RawCtxChainOwner.rawReceive, StateT.run,
      callsH]
    by_cases empty : raw.isEmpty = true
    · simp only [empty, ite_true]
      change simulateQ (CellService.worldZero setup.source root) (pure ((RawCtxChainOwner.publish before (before.kernel, .None), primitive), previous)) = _
      simp only [simulateQ_pure]
      rfl
    · simp only [empty, Bool.false_eq_true, ite_false]
      cases decoded : decode raw with
      | none =>
        change simulateQ (CellService.worldZero setup.source root) (pure ((RawCtxChainOwner.publish before (before.kernel, .None), primitive), previous)) = _
        simp only [simulateQ_pure]
        rfl
      | some frame =>
        by_cases valid : RawCtxReceive.ValidFrame before.expectedSender before.associatedData frame
        · simp only [valid, ite_true, bind_pure_comp]
          let work := RawCtxChainReceive.execute (Plaintext := RawCtxWholeOwner.Decrypted) before.kernel frame.sequence (⟨raw, frame, before.associatedData⟩ : RawCtxWholeOwner.OpenContext)
          let left := simulateQ (receiveLabelsH cellH (nativeBackendH setup codec reserve)) work
          let right := simulateQ (receiveLabelsH
            (productionCell setup.source root)
            (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)) work
          change simulateQ (CellService.worldZero setup.source root) (((RawCtxChainOwner.publish before <$> left).run primitive).run previous) =
            (((RawCtxChainOwner.publish before <$> right).run primitive).run previous)
          exact mapped_source setup.source root (RawCtxChainOwner.publish before) left right primitive previous (receiveProgram_source setup codec reserve root work primitive previous)
        · simp only [valid, ite_false]
          change simulateQ (CellService.worldZero setup.source root) (pure ((RawCtxChainOwner.publish before (before.kernel, .None), primitive), previous)) = _
          simp only [simulateQ_pure]
          rfl


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.owner_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.owner_source
