-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsTokenStage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsCompletionLift
/-! Beacon root interception preserves its actual persistent snapshot and both local state layers. The original root callback is projected before any outer Finish commit. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)
variable (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
variable (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
local notation "OState" => List (Option Handle) × StateH n source P KemSK
local notation "driverH" => beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime index

/-- The actual Beacon root branch projects its unmasked persistent snapshot while retaining both unchanged local state layers. -/
theorem beacon_root_source
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Request)
    (before : OState) (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((((driverH (.inl query)).run owners).run environment).run before) =
      (fun result => (((result.1, owners), environment), result.2)) <$>
        (byteRootProgram cfg.setup.hmac index pinned query).run (projectReference cfg.setup.source pinned before) := by
  have compared := congrArg (fun work =>
    (fun result => (((result.1, owners), environment), result.2)) <$> work)
    (root_program_lift cfg.setup.hmac cfg.setup.source pinned index query before prior.live)
  simp only [beaconDriverH, beacon_base_run, simulateQ_map, Functor.map_map, Prod.map_def, id_eq, cells] at compared ⊢
  convert compared using 1
  rfl


private theorem beacon_root_program_run (pending : agreement.RootKdfPending)
    (word : RegistrationNativeSecretWord.Word) (before : OState) :
    ((((simulateQ driverH (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word))).run owners).run environment).run before) =
      (fun result => (((result.1, owners), environment), result.2)) <$>
        (simulateQ (rootProgramH cfg.setup.hmac index)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word)).run before := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program,
    simulateQ_map, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift,
    beaconDriverH, beacon_base_run, StateT.run_map, Functor.map_map]


/-- Actual Beacon root completion resumes the original pending source continuation while retaining the reached map and both local states. -/
theorem beacon_completion_source (pending : agreement.RootKdfPending)
    (word : RegistrationNativeSecretWord.Word) (before : OState) (prior : InvW cfg.setup.hmac before.2) :
    (fun result =>
      (((RustM.ok (RegistrationNativePlatformPublicAdapterArchivalRootReference.interpret
        (sourceRoots cfg.setup.source pinned result.2.2.1.1) result.1.1.1), result.1.1.2), result.1.2),
        projectReference cfg.setup.source pinned result.2)) <$>
      simulateQ (cells cfg pinned)
        ((((simulateQ driverH (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word))).run owners).run environment).run before) =
      (fun result => (((result.1, owners), environment), result.2)) <$>
        (byteRootCompletion cfg.setup.hmac index pinned pending word).run (projectReference cfg.setup.source pinned before) := by
  have compared := congrArg (fun work =>
    (fun result => (((result.1, owners), environment), result.2)) <$> work)
    (completion_program_lift cfg.setup.hmac cfg.setup.source pinned index pending word before prior.live)
  simpa only [beacon_root_program_run, simulateQ_map, Functor.map_map, cells] using compared


/-- The reached Beacon root completion derives invariant preservation and token coherence from its actual presence reply. -/
theorem beacon_completion_inv (pending : agreement.RootKdfPending)
    (word : RegistrationNativeSecretWord.Word) (before : OState)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion ×
      RegistrationNativeBeaconFrontend.State source) × EnvH) × OState)
    (prior : InvW cfg.setup.hmac before.2)
    (supported : result ∈ support
      ((((simulateQ driverH (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word))).run owners).run environment).run before)) :
    InvW cfg.setup.hmac result.2.2 ∧
      CompletionKnown cfg.setup.hmac result.2.2.2.1 result.2.2.1.1 result.1.1.1 := by
  rw [beacon_root_program_run] at supported
  simp only [support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact completion_inv cfg.setup.hmac index pending word before actual prior first

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.beacon_root_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.beacon_root_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.beacon_completion_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.beacon_completion_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.beacon_completion_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.beacon_completion_inv
