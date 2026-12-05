-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconKdfShape
/-! Initial and symmetric derivation callbacks produce the actual fixed-source replies and append their original local markers without World effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}

theorem beacon_initial_callback_native (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (request : ratchet.InitialRatchetKdfRequest)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH) :
    (((RegistrationNativeBeaconFrontend.record (n := n) setup wire (.initialKdf request)).run owners).run environment) =
      pure ((.Some (RawCtxSourceHkdf.initialResponse setup.source.crypto request), owners),
        {environment with recordRequests := environment.recordRequests ++ [RegistrationWorldAgreement.recordCall (.initialKdf request)]}) := by
  rw [RegistrationNativeRecordJournal.record_eq]
  simp only [RegistrationNativeRecordJournal.unlogged, RegistrationNativeBeaconFrontend.sample]
  rfl

theorem beacon_ratchet_callback_native (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (request : ratchet.SymmetricRatchetKdfRequest)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH) :
    (((RegistrationNativeBeaconFrontend.record (n := n) setup wire (.ratchetKdf request)).run owners).run environment) =
      pure ((.Some (RawCtxSourceHkdf.response setup.source.crypto request), owners),
        {environment with recordRequests := environment.recordRequests ++ [RegistrationWorldAgreement.recordCall (.ratchetKdf request)]}) := by
  rw [RegistrationNativeRecordJournal.record_eq]
  have produced : (RegistrationRecordPrimitives.implementation (Auxiliary := Unit) setup.source wire.frameWrite
      (.ratchetKdf request)).run ((), ∅) =
      pure (.Some (RawCtxSourceHkdf.response setup.source.crypto request), ((), ∅)) := rfl
  simp only [RegistrationNativeRecordJournal.unlogged, produced,
    map_pure, RegistrationNativeBeaconFrontend.sample, simulateQ_pure]
  rfl

theorem beacon_initial_callback (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (request : ratchet.InitialRatchetKdfRequest)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × StateH n source P KemSK) :
    ((((beaconRecordsH setup wire (.initialKdf request)).run owners).run environment).run before) =
      pure (((.Some (RawCtxSourceHkdf.initialResponse setup.source.crypto request), owners),
        {environment with recordRequests := environment.recordRequests ++ [RegistrationWorldAgreement.recordCall (.initialKdf request)]}), before) := by
  unfold beaconRecordsH frontendObservedH
  simp only [StateT.run]
  rfl

theorem beacon_ratchet_callback (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (request : ratchet.SymmetricRatchetKdfRequest)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × StateH n source P KemSK) :
    ((((beaconRecordsH setup wire (.ratchetKdf request)).run owners).run environment).run before) =
      pure (((.Some (RawCtxSourceHkdf.response setup.source.crypto request), owners),
        {environment with recordRequests := environment.recordRequests ++ [RegistrationWorldAgreement.recordCall (.ratchetKdf request)]}), before) := by
  unfold beaconRecordsH frontendObservedH
  simp only [StateT.run]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_initial_callback_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_initial_callback_native
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_ratchet_callback_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_ratchet_callback_native
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_initial_callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_initial_callback
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_ratchet_callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_ratchet_callback
