-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordNativeWord

/-! The concrete native directional KDF/open/seal labels are exact full-state embeddings of the original primitive/platform/frame callbacks. Global pure/bind algebra is supplied internally by the actual embedding; no caller body or frame certificate is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
variable {I Reader Response E X : Type} {base : OracleSpec I}

/-- Exact pure/bind laws of the concrete complete-state embedding supply its polymorphic monad-hom witness internally. -/
theorem native_record_work_hom :
    Cslib.IsMonadHom (RecordPrimitiveM P)
      (StateT Frames (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
        (n := n) (source := source) (P := P) (KemSK := KemSK)))
      (fun {_} work => nativeRecordWork work) :=
  Cslib.IsMonadHom.mk' (fun _ => native_record_work_pure _) (fun _ _ => native_record_work_bind _ _)

/-- The same adaptive original oracle program commutes with the exact complete-state embedding, retaining every reached state rather than using run'. -/
theorem native_record_work_simulate {spec : OracleSpec X}
    (implementation : QueryImpl spec (RecordPrimitiveM P)) (work : OracleComp spec A) :
    nativeRecordWork (n := n) (source := source) (KemSK := KemSK) (simulateQ implementation work) =
      simulateQ (fun query => nativeRecordWork (implementation query)) work := by
  simpa only [simulateQ] using
    Cslib.IsMonadHom.map_pfunctorFreeMLiftM native_record_work_hom implementation work

/-- Original cell forwarding keeps its actual entire platform/frame state while retaining the same Cell/coin computation. -/
theorem native_cell_program (work : OracleComp (CellService.Spec + unifSpec) A) :
    simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH (P := P)) work =
      (StateT.lift work : StateT (P × Frames) (OracleComp (CellService.Spec + unifSpec)) A) := by
  change simulateQ ((QueryImpl.id' (CellService.Spec + unifSpec)).liftTarget
    (StateT (P × Frames) (OracleComp (CellService.Spec + unifSpec)))) work = _
  rw [simulateQ_liftTarget, simulateQ_id']
  rfl

/-- The literal directional KDF performs the same one chain step and original one primitive charge in the original full changing carrier. -/
theorem native_frame_derive_record_work
    (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH) :
    nativeFrameDerive (n := n) (source := source) (P := P) (KemSK := KemSK) chain =
      nativeRecordWork (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.deriveH
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH chain) := by
  funext past before
  change ((nativeFrameDerive chain).run past).run before =
    ((nativeRecordWork (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.deriveH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH chain)).run past).run before
  simp only [nativeFrameDerive, StateT.run_lift, bind_pure_comp, StateT.run_map,
    native_record_work_run]
  change (fun result => ((result.1, past), result.2)) <$>
    ((fun result => (result.1, replaceSourceRecord
      {before.1.1.server.world.world with primitive := result.2} before)) <$>
      ((fun result => (result, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive
        before.1.1.server.world.world.primitive)) <$>
        simulateQ (QueryImpl.id' (CellService.Spec + unifSpec))
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chainStep chain))) =
    (fun result => ((result.1.1, result.2.2), recordNativeCommit before result.1.2 result.2.1)) <$>
      (((fun result => (result, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive
        before.1.1.server.world.world.primitive)) <$>
        simulateQ RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chainStep chain)).run
        (before.1.1.platform, past))
  rw [native_cell_program, StateT.run_map, StateT.run_lift]
  simp only [simulateQ_id', bind_pure_comp, Functor.map_map]
  rfl


/-- Every actual optional native pending opening is the literal original callback in the exact primitive/platform/frame embedding. Both chain fields remain original opaque handles. -/
theorem native_receive_open_record_work
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxInterpretedOpening.Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH RatchetMaterial RawCtxWholeOwner.OpenContext) :
    nativeReceiveOpen (n := n) (source := source) setup codec reserve pending =
      nativeRecordWork (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.receiveLabelsH
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve) (.inr pending)) := by
  simp only [nativeReceiveOpen, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.receiveLabelsH,
    RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.receiveNative, QueryImpl.compose,
    native_record_work_simulate, ← native_backend_record_work]
  rfl

/-- Every actual native pending seal/writer is the literal original callback with all preparation/refusal/writer outcomes and reached state. -/
theorem native_send_seal_record_work
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Seal RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH RatchetMaterial RawCtxSourceSend.SealContext) :
    nativeSendSeal (n := n) (source := source) setup codec reserve pending =
      nativeRecordWork (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sendLabelsH
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve) (.inr pending)) := by
  simp only [nativeSendSeal, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sendLabelsH,
    RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.sendNative, QueryImpl.compose,
    native_record_work_simulate, ← native_backend_record_work]
  rfl

/-- The complete native receive query interface supplies every concrete original callback law internally, without a body-source certificate. -/
theorem native_receive_labels_record_work
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (query : (ReceiveLabelSpec RatchetMaterial).Domain) :
    nativeReceiveLabels (n := n) (source := source) setup codec reserve query =
      nativeRecordWork (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.receiveLabelsH
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve) query) := by
  cases query with
  | inl chain => exact native_frame_derive_record_work chain
  | inr pending => exact native_receive_open_record_work setup codec reserve pending

/-- The complete native send query interface supplies the original KDF and all-outcome seal/writer callback laws internally. -/
theorem native_send_labels_record_work
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (query : (SendLabelSpec RatchetMaterial).Domain) :
    nativeSendLabels (n := n) (source := source) setup codec reserve query =
      nativeRecordWork (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sendLabelsH
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve) query) := by
  cases query with
  | inl chain => exact native_frame_derive_record_work chain
  | inr pending => exact native_send_seal_record_work setup codec reserve pending


/-- Every adaptive receive-label program is the exact embedding of its original full changing primitive/platform/frame program. Concrete callback equalities are supplied internally. -/
theorem native_receive_labels_program
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (work : OracleComp (ReceiveLabelSpec RatchetMaterial) A) :
    simulateQ (nativeReceiveLabels (n := n) (source := source) setup codec reserve) work =
      nativeRecordWork (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.receiveLabelsH
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve)) work) := by
  rw [native_record_work_simulate]
  exact congrArg (fun implementation => simulateQ implementation work)
    (funext (native_receive_labels_record_work setup codec reserve))

/-- Every adaptive send-label program retains the same original stateful computation and complete reached primitive/platform/frames. -/
theorem native_send_labels_program
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (work : OracleComp (SendLabelSpec RatchetMaterial) A) :
    simulateQ (nativeSendLabels (n := n) (source := source) setup codec reserve) work =
      nativeRecordWork (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sendLabelsH
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve)) work) := by
  rw [native_record_work_simulate]
  exact congrArg (fun implementation => simulateQ implementation work)
    (funext (native_send_labels_record_work setup codec reserve))

/-- The actual native receive companion is exactly the original BOTH-chain receive controller in the complete native Word embedding, including skip recursion, rollback and optional opening failure. -/
theorem native_receive_record_work
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH) (target : Std.U64)
    (context : RawCtxWholeOwner.OpenContext) :
    nativeReceive (n := n) (source := source) setup codec reserve entry target context =
      nativeRecordWork ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.callsH
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve)).receive
          entry target context) :=
  native_receive_labels_program setup codec reserve (RawCtxChainReceive.execute entry target context)

/-- The actual native send companion is exactly the original BOTH-chain send controller, retaining actual advancement even after optional seal/writer failure. -/
theorem native_send_record_work
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH)
    (context : RawCtxSourceSend.SealContext) :
    nativeSend (n := n) (source := source) setup codec reserve entry context =
      nativeRecordWork ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.callsH
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve)).send
          entry context) :=
  native_send_labels_program setup codec reserve (RawCtxChainSend.execute entry context)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_hom
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_simulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_simulate
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_cell_program' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_cell_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_frame_derive_record_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_frame_derive_record_work
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_receive_open_record_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_receive_open_record_work
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_send_seal_record_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_send_seal_record_work
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_receive_labels_record_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_receive_labels_record_work
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_send_labels_record_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_send_labels_record_work
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_receive_labels_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_receive_labels_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_send_labels_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_send_labels_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_receive_record_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_receive_record_work
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_send_record_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_send_record_work

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_hom includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_pure,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_bind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_simulate includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_hom,
  Cslib.IsMonadHom.map_pfunctorFreeMLiftM]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_frame_derive_record_work includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeFrameDerive,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeRecordWork,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_cell_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_receive_open_record_work includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_simulate]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_send_seal_record_work includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_simulate]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_receive_labels_program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_receive_labels_record_work,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_simulate]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_send_labels_program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_send_labels_record_work,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_simulate]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_send_record_work includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_send_labels_program,
  BeaconcryptCore.Computational.RawCtxChainSend.execute]
