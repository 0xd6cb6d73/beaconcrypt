-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconFrontendMap
/-! The complete first-opening commitment suffix retains both local poststates and the actual observed source state. Only a successful completed kernel is rendered; every negative result remains literal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}

noncomputable def renderOpen (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : PqxdhSecretInputKdf.RootOutput) :
    OpenResultH → RustM (core.result.Result registration.CompletedBeacon pqxdh.BeaconAborted) :=
  RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome
    (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.nativeCompleted (renderKernel crypto root))

noncomputable def renderOpenLocal (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : PqxdhSecretInputKdf.RootOutput) :
    ((OpenResultH × RegistrationNativeBeaconFrontend.State source) × EnvH) →
      ((RustM (core.result.Result registration.CompletedBeacon pqxdh.BeaconAborted) ×
        RegistrationNativeBeaconFrontend.State source) × EnvH) :=
  Prod.map (Prod.map (renderOpen crypto root) id) id

variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)
variable (wire : RegistrationNativeWire.Wire)

theorem source_beacon_record_program {Value : Type} (work : OracleComp RegistrationRecordPrimitives.Spec Value) :
    simulateQ (sourceBeaconRecords cfg wire) work =
      RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
        (simulateQ (RegistrationNativeBeaconFrontend.record cfg.setup wire) work)
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.simulate_quiet RegistrationRecordPrimitives.Spec _
          (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.record_quiet cfg.setup wire) work) :=
  (frontend_simulate RegistrationRecordPrimitives.Spec _
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.record_quiet cfg.setup wire) work _).symm

theorem beacon_record_frontend_source {Value : Type} (work : OracleComp RegistrationRecordPrimitives.Spec Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((simulateQ (beaconRecordsH cfg.setup wire) work).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
          (simulateQ (RegistrationNativeBeaconFrontend.record cfg.setup wire) work)
          (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.simulate_quiet RegistrationRecordPrimitives.Spec _
            (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.record_quiet cfg.setup wire) work)).run
            owners).run environment)).run (projectObserved cfg.setup.source root before) := by
  rw [← source_beacon_record_program]
  exact beacon_records_program_source cfg index root exposed wire work owners environment before

theorem beacon_commitment_suffix_source
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.Pending ChainH ChainH)
    (transcript : commitment.CommitmentTranscript)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    Prod.map (renderOpenLocal cfg.setup.source root) (projectObserved cfg.setup.source root) <$>
      simulateQ (cells cfg root)
        ((((simulateQ (beaconRecordsH cfg.setup wire)
          (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.commitment ready pending transcript)).run
            owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((simulateQ (sourceBeaconRecords cfg wire)
          (RegistrationBeaconRecordExecutor.program (.CommitmentRequested
            (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.native
              (fun chain => RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize cfg.setup.source
                (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot cfg.setup.source root) (chainHandle chain))
              (fun chain => RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize cfg.setup.source
                (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot cfg.setup.source root) (chainHandle chain))
              (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.native roots ready) pending transcript)))).run
                owners).run environment)).run (projectObserved cfg.setup.source root before) := by
  have compared := congrArg (fun work => Prod.map (renderOpenLocal cfg.setup.source root) id <$> work)
    (beacon_records_program_source cfg index root exposed wire
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.commitment ready pending transcript)
      owners environment before)
  rw [RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.commitment_source]
  simp only [renderOpenLocal, renderOpen, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map_def, id_eq] at compared ⊢
  exact compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.renderOpen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.renderOpen
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.renderOpenLocal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.renderOpenLocal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_record_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_record_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_record_frontend_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_record_frontend_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_commitment_suffix_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_commitment_suffix_source
