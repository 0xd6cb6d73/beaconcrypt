-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordReceiveBase
/-! The original complete finite send retains the physical owner table jointly with every actual KDF/seal/writer result and charged state. Callback provenance is discharged internally, without a caller execution or writer-success certificate. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The actual send metadata wrapper retains every optional seal result and its SAME reached physical table and full state. -/
theorem record_send_seal_physical_owners_tag (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Seal ChainH ChainH Slot RawCtxSourceSend.SealContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (recordPhysicalOwners result.2, result)) <$>
      (((erasedRecordSendSeal decode reserve pending).run frames).run before) =
    (fun result => (recordPhysicalOwners before, result)) <$>
      (((erasedRecordSendSeal decode reserve pending).run frames).run before) := by
  have joined := congrArg (fun work => (fun tagged =>
    (tagged.1, ((Option.map (fun ciphertext =>
      (⟨ciphertext, pending.context.targetId, pending.sequence⟩ : RawCtxSourceSend.Encrypted)) tagged.2.1.1,
      tagged.2.1.2), tagged.2.2))) <$> work)
    (record_sealing_physical_owners_tag decode reserve
      ⟨pending.material, pending.sequence, pending.context⟩ frames before)
  simp only [erasedRecordSendSeal, StateT.run_map, Functor.map_map] at joined ⊢
  convert joined using 1

/-- The original frame-lifted derive keeps the physical table jointly with its actual derived pair, frames and charged state. -/
theorem record_frame_derive_physical_owners_tag (chain : ChainH)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (recordPhysicalOwners result.2, result)) <$>
      (((StateT.lift (erasedRecordDerive chain) :
        StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
          (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)) (ChainH × Slot)).run frames).run before) =
    (fun result => (recordPhysicalOwners before, result)) <$>
      (((StateT.lift (erasedRecordDerive chain) :
        StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
          (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)) (ChainH × Slot)).run frames).run before) := by
  have joined := congrArg (fun work => (fun tagged =>
    (tagged.1, ((tagged.2.1, frames), tagged.2.2))) <$> work)
    (record_derive_physical_owners_tag chain before)
  change (fun result => (recordPhysicalOwners result.2, result)) <$>
      ((fun actual => (actual, frames)) <$> erasedRecordDerive chain).run before =
    (fun result => (recordPhysicalOwners before, result)) <$>
      ((fun actual => (actual, frames)) <$> erasedRecordDerive chain).run before
  simp only [StateT.run_map, Functor.map_map] at joined ⊢
  convert joined using 1

/-- Exhaustion or the original actual KDF-then-seal path retains the entering physical table jointly with the complete original result; no whole-Word KDF bound is claimed. -/
theorem record_send_program_physical_owners_tag (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (start : RawCtxChainSend.Start ChainH ChainH Slot RawCtxSourceSend.SealContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (recordPhysicalOwners result.2, result)) <$>
      (((simulateQ (erasedRecordSendLabels decode reserve) (RawCtxChainSend.program start)).run frames).run before) =
    (fun result => (recordPhysicalOwners before, result)) <$>
      (((simulateQ (erasedRecordSendLabels decode reserve) (RawCtxChainSend.program start)).run frames).run before) := by
  cases start with
  | exhausted entry context => rfl
  | requested pending =>
    simp only [RawCtxChainSend.program, simulateQ_bind, simulateQ_query, simulateQ_pure,
      OracleSpec.query, OracleQuery.cont, OracleQuery.mk,
      PFunctor.Obj.mk, PFunctor.Obj.fst, PFunctor.Obj.snd, id_map,
      erasedRecordSendLabels, StateT.run_bind, StateT.run_pure]
    apply record_tag_bind _ _ (fun head => recordPhysicalOwners head.2) _ _
    · exact record_frame_derive_physical_owners_tag pending.request frames before
    · intro head
      rcases head with ⟨⟨reply, reachedFrames⟩, reached⟩
      have joined := congrArg (fun work => (fun tagged =>
        (tagged.1, ((((RawCtxChainSend.ready pending reply).advanced, tagged.2.1.1),
          tagged.2.1.2), tagged.2.2))) <$> work)
        (record_send_seal_physical_owners_tag decode reserve
          (RawCtxChainSend.ready pending reply) reachedFrames reached)
      simp only [bind_pure_comp, Functor.map_map] at joined ⊢
      convert joined using 1 <;> rfl

/-- Actual complete send computes its original start internally and retains the physical table with every optional ciphertext, frame and charged state. -/
theorem record_send_physical_owners_tag (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (recordPhysicalOwners result.2, result)) <$>
      (((erasedRecordSend decode reserve entry context).run frames).run before) =
    (fun result => (recordPhysicalOwners before, result)) <$>
      (((erasedRecordSend decode reserve entry context).run frames).run before) := by
  exact record_send_program_physical_owners_tag decode reserve
    (RawCtxChainSend.normalBegin entry context) frames before

/-- Original empty/nonempty owner send publishes its actual returned kernel without changing the SAME reached physical table or losing its full reply/state result. -/
theorem record_send_owner_physical_owners_tag {Metadata : Type}
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (plaintext : Pqxdh.Bytes) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (recordPhysicalOwners result.2, result)) <$>
      erasedRecordSendOwner reserve sender plaintext owner frames before =
    (fun result => (recordPhysicalOwners before, result)) <$>
      erasedRecordSendOwner reserve sender plaintext owner frames before := by
  unfold erasedRecordSendOwner
  split
  · rfl
  · have joined := congrArg (fun work => (fun tagged =>
      (tagged.1, (((tagged.2.1.1.2, {owner with kernel := tagged.2.1.1.1}),
        tagged.2.1.2), tagged.2.2))) <$> work)
      (record_send_physical_owners_tag RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
        reserve owner.kernel ⟨plaintext, owner.expectedSender, sender, owner.associatedData⟩ frames before)
    simp only [Functor.map_map] at joined ⊢
    convert joined using 1

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_seal_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_seal_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_frame_derive_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_frame_derive_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_program_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_program_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_physical_owners_tag

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_seal_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_physical_owners_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_frame_derive_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_derive_physical_owners_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_program_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_tag_bind,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_frame_derive_physical_owners_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_seal_physical_owners_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_program_physical_owners_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_physical_owners_tag]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
