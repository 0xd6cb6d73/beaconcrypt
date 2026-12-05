-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsNativeWork
/-! Actual ordinary records preserve the private reference invariant because they update only World and platform fields. Their original getter and final masks retain roots, tokens, cache and immutable receipts on every supported result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I E Reader Response : Type} {base : OracleSpec I}

theorem inv_record_world (hmac : PqxdhSecretInputKdf.HmacSha512) (before : StateH n source P KemSK)
    (world : WorldH n) (platform : P) (prior : InvW hmac before) :
    InvW hmac ((withRecordWorldH before.1.1 world platform, before.1.2), before.2) :=
  ⟨prior.cacheKinds, prior.live, prior.saved, prior.replies⟩

theorem inv_mask (hmac : PqxdhSecretInputKdf.HmacSha512) (before : StateH n source P KemSK)
    (prior : InvW hmac before) : InvW hmac ((maskNativeH before.1.1, before.1.2), before.2) :=
  ⟨prior.cacheKinds, prior.live, prior.saved, prior.replies⟩

theorem get_native_run (before : StateH n source P KemSK) :
    getNativeH.run before = pure (maskNativeH before.1.1, ((maskNativeH before.1.1, before.1.2), before.2)) := by
  simp only [getNativeH, nativeWorkH, StateT.run, map_pure]

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)

theorem record_work_inv (query : PqxdhRecordLiftInterface.RecordQuery) (before : StateH n source P KemSK)
    (result : (PqxdhRecordLiftInterface.RecordSpec .O).Range query × StateH n source P KemSK)
    (prior : InvW setup.hmac before)
    (supported : result ∈ support ((recordWorkH setup codec reserve route query).run before)) :
    InvW setup.hmac result.2 := by
  simp only [recordWorkH, nativeWorkH, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _first, rfl⟩ := supported
  exact inv_record_world setup.hmac before actual.1.2 actual.2 prior

private theorem finish_inv {Value : Type}
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (maintains : ∀ actual ∈ support (work.run before), InvW hmac actual.2)
    (supported : result ∈ support ((finishNativeH work).run before)) : InvW hmac result.2 := by
  simp only [finishNativeH, StateT.run, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact inv_mask hmac actual.2 (maintains actual first)

theorem record_inv (query : PqxdhRecordLiftInterface.RecordQuery) (before : StateH n source P KemSK)
    (result : (PqxdhRecordLiftInterface.RecordSpec .O).Range query × StateH n source P KemSK)
    (prior : InvW setup.hmac before)
    (supported : result ∈ support ((recordH setup codec reserve route query).run before)) :
    InvW setup.hmac result.2 := by
  cases query with
  | inl query =>
    exact finish_inv setup.hmac _ before result
      (fun actual first => record_work_inv setup codec reserve route (.inl query) before actual prior first) supported
  | inr query =>
    rcases query with ⟨owner, (plaintext | raw)⟩
    all_goals
      simp only [recordH, StateT.run_bind, get_native_run, pure_bind] at supported
      cases found : (maskNativeH before.1.1).beacons[owner]? with
      | none =>
        simp only [found, StateT.run_pure, mem_support_pure_iff] at supported
        exact supported.symm ▸ inv_mask setup.hmac before prior
      | some selected =>
        simp only [found] at supported
        refine finish_inv setup.hmac _ _ result ?_ supported
        intro actual first
        first
        | exact record_work_inv setup codec reserve route (.inr (selected.worldOwner, .inl plaintext))
            ((maskNativeH before.1.1, before.1.2), before.2) actual
            (inv_mask setup.hmac before prior) first
        | exact record_work_inv setup codec reserve route (.inr (selected.worldOwner, .inr raw))
            ((maskNativeH before.1.1, before.1.2), before.2) actual
            (inv_mask setup.hmac before prior) first

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.inv_record_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.inv_record_world
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.inv_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.inv_mask
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.get_native_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.get_native_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.record_work_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.record_work_inv
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.record_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.record_inv
