-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesViewFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReadsByteGet
/-! The actual public view is its original one-Get byte lowering with the same native mask and complete private suffix. The opaque invariant follows from that literal mask. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : RootOutput)

theorem view_run (before : StateH n source P KemSK) :
    simulateQ (cells cfg root) (viewQueryH.run before) =
      pure (viewH (maskNativeH before.1.1), ((maskNativeH before.1.1, before.1.2), before.2)) := rfl

variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

theorem byte_view_run (before : StateB n source P KemSK) :
    (wordB cfg index target root .view).run before =
      pure (sourceView (RegistrationNativeKemServerState.mask before.1.1.1),
        RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.byteMask before) := by
  simp only [wordB, lower, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient,
    simulateQ_map, simulateQ_spec_query, StateT.run_map]
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleReads.byte_get_run cfg index root before]
  simp only [map_pure]

theorem view_word_source (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ (wordH cfg index target) (tau (interp cfg root) .view)).run before) =
      (wordB cfg index target root .view).run (projW cfg.setup.source root before) := by
  simp only [tau, simulateQ_map, simulateQ_spec_query, StateT.run_map, wordH,
    simulateQ_map, view_run, map_pure, Prod.map_def, id_eq, byte_view_run,
    interp, view_source, render_maskNativeH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.word_mask_render]
  rfl

theorem view_inv (before : StateH n source P KemSK)
    (result : View Handle × StateH n source P KemSK) (prior : InvW cfg.setup.hmac before)
    (supported : result ∈ support (simulateQ (cells cfg root) (viewQueryH.run before))) :
    InvW cfg.setup.hmac result.2 := by
  rw [view_run] at supported
  simp only [mem_support_pure_iff] at supported
  subst result
  exact RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.inv_mask cfg.setup.hmac before prior

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.view_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.view_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.byte_view_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.byte_view_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.view_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.view_word_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.view_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.view_inv
