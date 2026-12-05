-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconFrontendCertified
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive
/-! Beacon record callbacks retain their original local markers, World hash cache, actual production sampler and complete observed source state. The concrete record certificate is derived internally for every request and reply. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)



variable (wire : RegistrationNativeWire.Wire)

/-- The original Beacon record frontend remains the concrete source interpreter, including its local marker and sampler. -/
noncomputable def sourceBeaconRecords : QueryImpl RegistrationRecordPrimitives.Spec
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM
      (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State)) :=
  fun query => RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
    (RegistrationNativeBeaconFrontend.record cfg.setup wire query)
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.record_quiet cfg.setup wire query)

/-- Each actual Beacon record callback uses its original certified frontend source with all local poststates retained. -/
theorem beacon_records_source (query : RegistrationRecordPrimitives.Request)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((beaconRecordsH cfg.setup wire query).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
          (RegistrationNativeBeaconFrontend.record cfg.setup wire query)
          (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.record_quiet cfg.setup wire query)).run owners).run environment)).run
            (projectObserved cfg.setup.source root before) :=
  frontend_source_of_safe cfg index root exposed _ _ (RegistrationNativeBeaconPrefixSafe.record_safe cfg.setup wire query)
    owners environment before

/-- Every reached Beacon record callback keeps the private reference frame through all production outcomes. -/
theorem beacon_records_frame (query : RegistrationRecordPrimitives.Request)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((RegistrationRecordPrimitives.Spec.Range query × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((((beaconRecordsH cfg.setup wire query).run owners).run environment).run before)) :
    ReferenceFrame before.2 result.2.2 := frontend_frame _ _ owners environment before result supported

/-- Every adaptive Beacon record program retains its original source execution and all returned local and persistent states. -/
theorem beacon_records_program_source {Value : Type} (work : OracleComp RegistrationRecordPrimitives.Spec Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((simulateQ (beaconRecordsH cfg.setup wire) work).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((simulateQ (sourceBeaconRecords cfg wire) work).run owners).run environment)).run
          (projectObserved cfg.setup.source root before) := by
  induction work using OracleComp.inductionOn generalizing owners environment before with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, map_pure, Prod.map_def, id_eq]
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      simp only [sourceBeaconRecords] at ih ⊢
      rw [← beacon_records_source cfg index root exposed wire query owners environment before, bind_map_left]
      exact bind_congr (fun actual => ih actual.1.1.1 actual.1.1.2 actual.1.2 actual.2)

/-- Every actual adaptive Beacon record program retains the private root-reference frame on all outcomes. -/
theorem beacon_records_program_frame {Value : Type} (work : OracleComp RegistrationRecordPrimitives.Spec Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((Value × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support
      ((((simulateQ (beaconRecordsH cfg.setup wire) work).run owners).run environment).run before)) :
    ReferenceFrame before.2 result.2.2 := by
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      exact referenceFrame_refl before.2
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨actual, first, rest⟩ := supported
      exact referenceFrame_trans _ _ _ (beacon_records_frame cfg wire query owners environment before actual first)
        (ih actual.1.1.1 actual.1.1.2 actual.1.2 actual.2 result rest)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.sourceBeaconRecords' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.sourceBeaconRecords

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_records_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_records_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_records_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_records_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_records_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_records_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_records_program_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_records_program_frame
