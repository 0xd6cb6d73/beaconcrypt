-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconDriverKnown
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive
/-! The actual Beacon entry projects its original root-reference body while retaining every returned local owner and journal field. Its completion coherence is derived from the real finite driver. -/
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


/-- The full actual Beacon entry compares the original nested source body without discarding its returned root table or local state. -/
theorem beacon_entry_body_source (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) (prior : InvW cfg.setup.hmac before.2) :
    (fun result =>
      ((((result.1.1.1, sourceRoots cfg.setup.source root result.2.2.1.1), result.1.1.2), result.1.2),
        projectObserved cfg.setup.source root result.2)) <$>
      simulateQ (cells cfg root)
        ((((simulateQ (beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime index)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        ((((simulateQ (beaconDriverSource cfg index owner oneTime)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run
            (sourceRoots cfg.setup.source root before.2.1.1)).run owners).run environment)).run
              (projectObserved cfg.setup.source root before) := by
  have compared := beacon_entry_source cfg index root exposed owner oneTime authenticated ((owners, environment), before) prior
  rw [beacon_flat_h_program_run, beacon_flat_b_program_run] at compared
  have paired := congrArg (fun work => (fun result =>
    ((((result.1, result.2.1.1.1), result.2.1.1.2), result.2.1.2), result.2.2)) <$> work) compared
  simpa only [simulateQ_map, Functor.map_map, projectBeaconState, Prod.map_def, id_eq, Prod.mk.eta, id_map'] using paired

/-- The full actual nested Beacon entry retains the derived invariant and coherence of its reached root completion. -/
theorem beacon_entry_body_inv (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option Handle) × StateH n source P KemSK))
    (prior : InvW cfg.setup.hmac before.2)
    (supported : result ∈ support
      ((((simulateQ (beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime index)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run owners).run environment).run before)) :
    InvW cfg.setup.hmac result.2.2 ∧ OutcomeKnown cfg.setup.hmac result.2.2 result.1.1.1 := by
  have flattened : (result.1.1.1, ((result.1.1.2, result.1.2), result.2)) ∈ support
      ((simulateQ (beaconDriverFlatH cfg index exposed owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run ((owners, environment), before)) := by
    rw [beacon_flat_h_program_run, support_map]
    exact ⟨result, supported, rfl⟩
  exact beacon_entry_inv cfg index exposed owner oneTime authenticated ((owners, environment), before) _ prior flattened

omit primitives in
/-- The original completion selector retains the actually derived Beacon capability and introduces none on any other outcome. -/
theorem beacon_completion_known (hmac : PqxdhSecretInputKdf.HmacSha512) (state : StateH n source P KemSK)
    (reply : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (known : OutcomeKnown hmac state reply) :
    match RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion reply with
    | .ok (some ready) => KnownH hmac state.2.1 ready.reference (state.1.1.roots ready.reference)
    | _ => True := by
  cases reply with
  | fail failure => trivial
  | div => trivial
  | ok outcome =>
      cases outcome with
      | native frame => trivial
      | completed word completion =>
          cases completion with
          | rejected aborted => trivial
          | server ready => trivial
          | beacon ready => exact known

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_entry_body_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_entry_body_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_entry_body_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_entry_body_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_completion_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_completion_known
