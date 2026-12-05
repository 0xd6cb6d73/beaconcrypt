-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesBundleSource
/-! Actual mixed Bundle callbacks, adaptive bodies and their fresh local-state commit preserve all root-reference invariant fields. The writer and private provider may change their own reached coordinates. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Value : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)
local notation "handlerH" => bundleHandlerH cfg.setup cfg.checks cfg.representation cfg.created
  cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer

theorem bundle_query_frame (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((handlerH query).run before)) : ReferenceFrame before result.2 := by
  cases query with
  | inl trusted => exact trusted_query_frame cfg trusted before result supported
  | inr writer => exact platform_frame (cfg.writer writer) before result supported

theorem bundle_program_frame
    (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((simulateQ handlerH work).run before)) : ReferenceFrame before result.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      subst result
      exact referenceFrame_refl before
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨actual, first, later⟩ := supported
      exact referenceFrame_trans before actual.2 result.2
        (bundle_query_frame cfg query before actual first) (ih actual.1 actual.2 later)

theorem beacon_bundle_frame
    (work : RegistrationNativePlatformGenericBundle.M source RegistrationServerRoleBackend.State
      (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)) Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((beaconWorkH
      (RegistrationNativePlatformGenericBundle.evaluate handlerH work)).run before)) : ReferenceFrame before result.2 := by
  rw [beacon_work_run] at supported
  simp only [RegistrationNativePlatformGenericBundle.evaluate, StateT.run, support_map] at supported
  obtain ⟨actual, reached, rfl⟩ := supported
  exact referenceFrame_trans before actual.2 _
    (referenceFrame_trans before ((maskNativeH before.1.1, before.1.2), before.2) actual.2
      (mask_frame before) (bundle_program_frame cfg _ _ actual reached))
    (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoin_beacon_frame actual.1.1.2 actual.1.2 actual.2)

theorem bundle_frame (owner : Nat) (before : StateH n source P KemSK)
    (result : RustM (Option (alloc.vec.Vec U8)) × StateH n source P KemSK)
    (supported : result ∈ support ((bundleH cfg.setup cfg.checks cfg.representation cfg.created
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer owner).run before)) : ReferenceFrame before result.2 :=
  beacon_bundle_frame cfg (RegistrationNativePlatformGenericBundle.program E cfg.setup source owner) before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_query_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_query_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_program_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_program_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_bundle_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_bundle_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_frame
