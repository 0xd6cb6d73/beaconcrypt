-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReadsByteGet
/-! The actual read callback retains the original masked poststate and exact optional reply before the full source comparison. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

open RegistrationNativePlatformPublicAdapterLiveFsHandleRecords (sourceWord byteAmbient byteMask source_word_ambient)
variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : RootOutput)

variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

theorem read_run (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : StateH n source P KemSK) :
    simulateQ (cells cfg root)
      ((readQueryH cfg.created cfg.credential target transcript request).run before) =
      pure (readOf cfg.created cfg.credential
        (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop cfg.created cfg.credential target)
        transcript request (renderNative cfg.setup.source root (maskNativeH before.1.1)).1,
        ((maskNativeH before.1.1, before.1.2), before.2)) := by
  simp only [cells, readQueryH, StateT.run, simulateQ_bind, decision_source, pure_bind, simulateQ_pure]

theorem byte_read_run (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : StateB n source P KemSK) :
    (wordB cfg index target root (.read transcript request)).run before =
      pure (readOf cfg.created cfg.credential
        (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop cfg.created cfg.credential target)
        transcript request (RegistrationNativeKemServerState.mask before.1.1.1), byteMask before) := by
  simp only [wordB, lower, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient,
    simulateQ_map, simulateQ_spec_query, StateT.run_map]
  rw [byte_get_run cfg index root before]
  rfl


theorem read_source (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((readQueryH cfg.created cfg.credential target transcript request).run before) =
      (wordB cfg index target root (.read transcript request)).run (projW cfg.setup.source root before) := by
  rw [read_run cfg root target transcript request before,
    byte_read_run cfg index root target transcript request (projW cfg.setup.source root before)]
  simp only [map_pure, Prod.map_apply, id_eq,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.word_mask_render]
  rfl


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.read_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.read_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.byte_read_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.byte_read_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.read_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.read_source
