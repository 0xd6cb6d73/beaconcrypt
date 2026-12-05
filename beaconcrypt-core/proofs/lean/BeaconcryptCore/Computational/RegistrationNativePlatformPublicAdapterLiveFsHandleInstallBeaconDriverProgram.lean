-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconDriverLift
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive
/-! The finite actual Beacon agreement driver derives its ordinary-query restriction and preserves the complete original source state at each reached continuation. Actual native admission, failure and divergence use the same literal source program. -/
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



variable (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)



omit primitives in
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

local notation "HState" => (RegistrationNativeBeaconFrontend.State source × EnvH) × (List (Option Handle) × StateH n source P KemSK)
local notation "BState" => ((RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots ×
  RegistrationNativeBeaconFrontend.State source) × EnvH) ×
  (RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK)


private theorem beacon_program_lift {Value : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (allowed : work.AllQueriesSatisfy RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Allowed)
    (before : HState) (prior : InvW cfg.setup.hmac before.2.2) :
    Prod.map id (projectBeaconState cfg root) <$> simulateQ (cells cfg root)
      ((simulateQ (beaconDriverFlatH cfg index exposed owner oneTime) work).run before) =
      (simulateQ (beaconDriverFlatB cfg index root exposed owner oneTime) work).run (projectBeaconState cfg root before) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
      rfl
  | query_bind query next ih =>
      obtain ⟨head, tail⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp allowed
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      rw [← beacon_driver_source cfg index root exposed owner oneTime query head before prior, bind_map_left]
      apply OracleComp.bind_congr_of_forall_mem_support
      intro actual supported
      have preserved := beacon_driver_inv cfg index exposed owner oneTime query before actual prior
        (PqxdhDeploymentEnvironment.support_simulateQ_subset (cells cfg root) _ supported)
      exact ih actual.1 (tail actual.1) actual.2 preserved

/-- The bounded actual Beacon driver derives its all-reply syntax restriction and retains the original complete source state. -/
theorem beacon_drive_source (fuel : Nat)
    (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame)
    (before : HState) (prior : InvW cfg.setup.hmac before.2.2) :
    Prod.map id (projectBeaconState cfg root) <$> simulateQ (cells cfg root)
      ((simulateQ (beaconDriverFlatH cfg index exposed owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before) =
      (simulateQ (beaconDriverFlatB cfg index root exposed owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run (projectBeaconState cfg root before) :=
  beacon_program_lift cfg index root exposed owner oneTime _
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.drive_allowed fuel frame) before prior

/-- Literal Beacon native admission retains both failures and every bounded ordinary or root continuation. -/
theorem beacon_admission_source (fuel : Nat) (result : RustM agreement.AgreementEffect) (word : RegistrationNativeSecretWord.Word)
    (before : HState) (prior : InvW cfg.setup.hmac before.2.2) :
    Prod.map id (projectBeaconState cfg root) <$> simulateQ (cells cfg root)
      ((simulateQ (beaconDriverFlatH cfg index exposed owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission fuel result word)).run before) =
      (simulateQ (beaconDriverFlatB cfg index root exposed owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission fuel result word)).run (projectBeaconState cfg root before) :=
  beacon_program_lift cfg index root exposed owner oneTime _
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission_allowed fuel result word) before prior

/-- Full actual Beacon Entry uses its own original admission without a successful-authentication or caller driver premise. -/
theorem beacon_entry_source (authenticated : registration.AuthenticatedResponse)
    (before : HState) (prior : InvW cfg.setup.hmac before.2.2) :
    Prod.map id (projectBeaconState cfg root) <$> simulateQ (cells cfg root)
      ((simulateQ (beaconDriverFlatH cfg index exposed owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run before) =
      (simulateQ (beaconDriverFlatB cfg index root exposed owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run (projectBeaconState cfg root before) :=
  beacon_admission_source cfg index root exposed owner oneTime 9 _
    RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial before prior

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_drive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_drive_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_admission_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_admission_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_entry_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_entry_source
