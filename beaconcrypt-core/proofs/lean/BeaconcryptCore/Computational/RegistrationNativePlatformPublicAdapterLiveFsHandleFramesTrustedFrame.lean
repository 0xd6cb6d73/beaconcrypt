-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesCreate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsFrame
/-! Actual trusted Beacon callbacks and their adaptive programs preserve the cache, root map, live tokens and immutable receipts. Their fresh local-state commit preserves those same fields without a success or source-equality premise. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)
local notation "trustedH" => trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created
  cfg.selected cfg.pairs cfg.publicKey cfg.challenge

theorem trusted_query_frame (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((trustedH query).run before)) : ReferenceFrame before result.2 := by
  rcases query with world | other | pool | encapsulation
  · simp only [trustedCreateH, finishNativeH, StateT.run, support_map] at supported
    obtain ⟨actual, reached, rfl⟩ := supported
    exact referenceFrame_trans before actual.2 _
      (world_frame (effectsH world) before actual reached) (mask_frame actual.2)
  · exact primitive_other_frame cfg.setup cfg.checks cfg.representation cfg.created.seed other before result supported
  · cases pool with
    | create =>
        exact kem_frame cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge false
          (.inr (.inl .create)) before result supported
    | reveal handle =>
        exact kem_frame cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge false
          (.inr (.inl (.reveal handle))) before result supported
    | decapsulate handle ciphertext =>
        simp only [trustedCreateH, StateT.run_pure, mem_support_pure_iff] at supported
        subst result
        exact referenceFrame_refl before
  · simp only [trustedCreateH, StateT.run_pure, mem_support_pure_iff] at supported
    subst result
    exact referenceFrame_refl before

theorem trusted_program_frame {Value : Type}
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((simulateQ trustedH work).run before)) : ReferenceFrame before result.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      subst result
      exact referenceFrame_refl before
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨actual, first, later⟩ := supported
      exact referenceFrame_trans before actual.2 result.2
        (trusted_query_frame cfg query before actual first) (ih actual.1 actual.2 later)

theorem beacon_trusted_frame {Value : Type}
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((beaconWorkH
      (RegistrationNativePlatformGenericBundle.liftLegacy trustedH work)).run before)) : ReferenceFrame before result.2 := by
  rw [beacon_work_run] at supported
  simp only [RegistrationNativePlatformGenericBundle.liftLegacy, StateT.run, support_map] at supported
  obtain ⟨actual, reached, rfl⟩ := supported
  exact referenceFrame_trans before actual.2 _
    (referenceFrame_trans before ((maskNativeH before.1.1, before.1.2), before.2) actual.2
      (mask_frame before) (trusted_program_frame cfg _ _ actual reached))
    (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoin_beacon_frame actual.1.1.2 actual.1.2 actual.2)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.trusted_query_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.trusted_query_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.trusted_program_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.trusted_program_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_trusted_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_trusted_frame
