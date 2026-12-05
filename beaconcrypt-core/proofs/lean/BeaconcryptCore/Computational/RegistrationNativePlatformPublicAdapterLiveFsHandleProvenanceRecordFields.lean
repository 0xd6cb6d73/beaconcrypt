-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceFinishFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
/-! Actual ordinary record operations change only their World and platform fields. Every result retains the exact root cache, live reference slots and permanent root receipts. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

variable {E I Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)

theorem record_work_frame (query : PqxdhRecordLiftInterface.RecordQuery) (before : StateH n source P KemSK)
    (result : (PqxdhRecordLiftInterface.RecordSpec .O).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((recordWorkH setup codec reserve route query).run before)) :
    ReferenceFrame before result.2 := by
  simp only [recordWorkH, nativeWorkH, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _first, rfl⟩ := supported
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem record_finish_frame {Value : Type}
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (framed : ∀ actual ∈ support (work.run before), ReferenceFrame before actual.2)
    (supported : result ∈ support ((finishNativeH work).run before)) : ReferenceFrame before result.2 := by
  simp only [finishNativeH, StateT.run, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact referenceFrame_trans before actual.2 _ (framed actual first) (mask_frame actual.2)

theorem record_frame (query : PqxdhRecordLiftInterface.RecordQuery) (before : StateH n source P KemSK)
    (result : (PqxdhRecordLiftInterface.RecordSpec .O).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((recordH setup codec reserve route query).run before)) :
    ReferenceFrame before result.2 := by
  cases query with
  | inl query =>
      exact record_finish_frame _ before result
        (fun actual first => record_work_frame setup codec reserve route (.inl query) before actual first) supported
  | inr query =>
      rcases query with ⟨owner, (plaintext | raw)⟩
      all_goals
        simp only [recordH, StateT.run_bind, RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.get_native_run, pure_bind] at supported
        cases found : (maskNativeH before.1.1).beacons[owner]? with
        | none =>
            simp only [found, StateT.run_pure, mem_support_pure_iff] at supported
            exact supported.symm ▸ mask_frame before
        | some selected =>
            simp only [found] at supported
            refine referenceFrame_trans before ((maskNativeH before.1.1, before.1.2), before.2) result.2 (mask_frame before) ?_
            refine record_finish_frame _ _ result ?_ supported
            intro actual first
            first
            | exact record_work_frame setup codec reserve route (.inr (selected.worldOwner, .inl plaintext))
                ((maskNativeH before.1.1, before.1.2), before.2) actual first
            | exact record_work_frame setup codec reserve route (.inr (selected.worldOwner, .inr raw))
                ((maskNativeH before.1.1, before.1.2), before.2) actual first

variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)

/-- Every public ordinary record and oversized-send constructor preserves exact private fields and has no root observation. -/
theorem low_ordinary_fields (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (belongs : queryClass (.low parsed query) = .ordinary) (before : StateH n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option Handle)) × StateH n source P KemSK)
    (supported : result ∈ support ((lowH cfg index parsed query).run before)) :
    ReceiptProgress index ([], before) (result.1.2, result.2) ∧
      result.2.1.1.server.sessions = before.1.1.server.sessions := by
  rcases query with ((coin | command) | refused)
  · cases belongs
  · cases command <;> try cases belongs
    all_goals
      simp only [lowH, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter,
        RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, typedH, runObservedH_lift, support_map] at supported
      obtain ⟨actual, first, rfl⟩ := supported
      have frame := record_frame cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route _ before _ first
      exact ⟨receiptProgress_frame index ([], before) _ frame rfl, frame.sessions⟩
  · cases refused
    all_goals
      simp only [lowH, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, typedH, runObservedH_lift, support_map] at supported
      obtain ⟨actual, first, rfl⟩ := supported
      have frame := record_frame cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route _ before _ first
      exact ⟨receiptProgress_frame index ([], before) _ frame rfl, frame.sessions⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.record_work_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.record_work_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.record_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.record_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_ordinary_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_ordinary_fields
