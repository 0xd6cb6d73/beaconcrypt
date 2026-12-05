-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesPreservation
/-! Every remaining public frame constructor satisfies the original world-zero source comparison and both invariant fields. This includes the actual raw coins, Create, Bundle, HMAC and hash programs, the complete view and private KEM provider, with all local replies, observations and poststates retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

theorem frames_word : ∀ root query state, queryClass query = .frames → InvW cfg.setup.hmac state →
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ (wordH cfg index target) (tau (interp cfg root) query)).run state) =
      (wordB cfg index target root query).run (projW cfg.setup.source root state) := by
  intro root query state belongs _prior
  cases query with
  | view => exact view_word_source cfg index root target state
  | low parsed query =>
      have compared := low_frame_source cfg index root parsed query belongs state
      simp only [tau, simulateQ_map, simulateQ_spec_query, StateT.run_map, wordH, wordB,
        lower, Functor.map_map, Prod.map_def, id_eq] at compared ⊢
      convert compared using 1
      all_goals rfl
  | read transcript request => cases belongs
  | kem handle => exact kem_word_source cfg index root target handle state

/-- The actual frame controllers discharge all three original class obligations without an additional callback or whole-execution premise. -/
theorem laws : ClassLaws cfg index target .frames :=
  ⟨frames_presH cfg index target, frames_presB cfg index target, frames_word cfg index target⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.frames_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.frames_word
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.laws

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.laws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.frames_word,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_work_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beaconSource,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.literal_beacon_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_literal_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundleEmbed,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_query_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_program_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_query_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_program_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_bundle_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundleBytes,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.literal_bundle_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_work_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.create_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.byte_kem_route,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.kem_word_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.kem_inv,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.literalSource,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.literal_program_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.low_frame_inv,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.raw_frame_syntax,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.typed_program_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.low_frame_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.observe_literal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.observe_typed_literal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.frames_presH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.frames_presB,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.trusted_query_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.trusted_program_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.trusted_query_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.trusted_program_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_trusted_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.hmac_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.typed_reference_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.typed_program_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.observed_typed_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.typed_observed_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.typed_frame_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.view_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.view_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.byte_view_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.view_word_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.view_inv,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.word_world_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.masked_world_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.world_leaf_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_install_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.resolve_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.nativeWorld,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.unused_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.mark_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.sampled_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.server_install_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.effects_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.server_update_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.ready_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.writer_source]
