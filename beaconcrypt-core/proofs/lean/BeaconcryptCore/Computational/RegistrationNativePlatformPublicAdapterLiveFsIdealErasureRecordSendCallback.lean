-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordSealing
/-! The original send callback wraps only an actual successful ciphertext with its pending target and sequence. Its KDF callback retains the incoming attempted-frame list and the same complete charged local state. These are the literal callbacks of the original finite send program. -/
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

/-- The SAME actual successful ciphertext keeps the original pending target/sequence, while None remains None. -/
noncomputable def erasedRecordSendSeal (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Seal ChainH ChainH Slot RawCtxSourceSend.SealContext) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)) (Option RawCtxSourceSend.Encrypted) :=
  Option.map (fun ciphertext => ⟨ciphertext, pending.context.targetId, pending.sequence⟩) <$>
    erasedRecordSealing decode reserve ⟨pending.material, pending.sequence, pending.context⟩

/-- The actual send metadata wrapper retains its SAME optional ciphertext/Frames/full reached state jointly. -/
theorem record_send_seal_view (direction : Direction) (position : Nat) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Seal ChainH ChainH Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (((Records.sendSeal decode reserve pending).run past).run before) =
      (((erasedRecordSendSeal (source := source) decode reserve pending).run past).run (slotView direction position before)) := by
  have law := record_sealing_view direction position decode reserve
    ⟨pending.material, pending.sequence, pending.context⟩ past before
  have mapped := congrArg (Functor.map (fun result =>
    ((Option.map (fun ciphertext => (⟨ciphertext, pending.context.targetId, pending.sequence⟩ : RawCtxSourceSend.Encrypted))
      result.1.1, result.1.2), result.2))) law
  simpa only [Records.sendSeal, erasedRecordSendSeal, StateT.run_map,
    Functor.map_map, Function.comp_def, Prod.map, Prod.map_apply, id_eq] using mapped

/-- The actual ciphertext metadata wrapping adds no query to its SAME original complete sealing callback. -/
theorem erased_record_send_seal_queries (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Seal ChainH ChainH Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (((erasedRecordSendSeal (source := source) decode reserve pending).run past).run before).AllQueriesSatisfy RetainedServiceQuery := by
  simp only [erasedRecordSendSeal, StateT.run_map]
  apply (finish_queries_map_iff RetainedServiceQuery _ _).mpr
  exact erased_record_sealing_queries decode reserve ⟨pending.material, pending.sequence, pending.context⟩ past before

/-- The original frame KDF callback preserves the incoming Frames and SAME complete derived chain/slot/charged state jointly. -/
theorem record_frame_derive_view (direction : Direction) (position : Nat) (chain : ChainH)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (((Records.frameDerive chain).run past).run before) =
      (((StateT.lift (erasedRecordDerive (source := source) chain) :
        StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
          (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)) (ChainH × Slot)).run past).run
        (slotView direction position before)) := by
  have law := record_derive_view direction position chain before
  have mapped := congrArg (Functor.map (fun result => ((result.1, past), result.2))) law
  simpa only [Records.frameDerive, StateT.run_lift, bind_pure_comp, StateT.run_map,
    Functor.map_map, Function.comp_def, Prod.map, Prod.map_apply, id_eq] using mapped

/-- The SAME actual frame-lifted KDF callback keeps only its original retained cell queries. -/
theorem erased_record_frame_derive_queries (chain : ChainH)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (((StateT.lift (erasedRecordDerive (source := source) chain) :
      StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
        (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)) (ChainH × Slot)).run past).run before).AllQueriesSatisfy
        RetainedServiceQuery := by
  simp only [StateT.run_lift, bind_pure_comp, StateT.run_map]
  apply (finish_queries_map_iff RetainedServiceQuery _ _).mpr
  exact record_derive_queries chain before

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordSendSeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordSendSeal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_seal_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_seal_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_send_seal_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_send_seal_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_frame_derive_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_frame_derive_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_frame_derive_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_frame_derive_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_seal_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_send_seal_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_sealing_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_frame_derive_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_derive_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_frame_derive_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_derive_queries]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
