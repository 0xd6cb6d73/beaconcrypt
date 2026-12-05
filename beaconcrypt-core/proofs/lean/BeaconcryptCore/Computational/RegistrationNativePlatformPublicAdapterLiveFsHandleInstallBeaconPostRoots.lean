-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconPostSource
/-! Post-agreement source comparison retains the private returned root table. The actual reference frame proves that every post branch returns the table reached by the agreement driver, while its World and local state changes remain present. -/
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

theorem beacon_completion_kind (hmac : PqxdhSecretInputKdf.HmacSha512) (state : StateH n source P KemSK)
    (reply : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (invariant : InvW hmac state) (known : OutcomeKnown hmac state reply) :
    match RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion reply with
    | .ok (some ready) => rootReferenceKind (state.1.1.roots ready.reference)
    | _ => True := by
  have capability := beacon_completion_known hmac state reply known
  cases completed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion reply with
  | fail error | div => trivial
  | ok value =>
    cases value with
    | none => trivial
    | some ready =>
      simp only [completed] at capability
      exact beacon_known_root_kind hmac state ready invariant capability

variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)
variable (wire : RegistrationNativeWire.Wire)

theorem beacon_post_rooted_source (publicIndex : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (kind : match ready with
      | .ok (some ready) => rootReferenceKind (before.2.1.1.roots ready.reference)
      | _ => True) :
    (fun result => ((((result.1.1.1, sourceRoots cfg.setup.source root result.2.2.1.1), result.1.1.2), result.1.2),
      projectObserved cfg.setup.source root result.2)) <$> simulateQ (cells cfg root)
        ((((beaconPostH cfg.setup wire publicIndex owner ready).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((((fun reply => (reply, sourceRoots cfg.setup.source root before.2.1.1)) <$>
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.post cfg.setup wire publicIndex owner
            (sourceRoots cfg.setup.source root before.2.1.1) ready).run owners).run environment))).run
              (projectObserved cfg.setup.source root before) := by
  have compared := congrArg (fun work => (fun result =>
    ((((result.1.1.1, sourceRoots cfg.setup.source root before.2.1.1), result.1.1.2), result.1.2), result.2)) <$> work)
    (beacon_post_source cfg index root exposed wire publicIndex owner ready owners environment before kind)
  have stable :
      (fun result => ((((result.1.1.1, sourceRoots cfg.setup.source root result.2.2.1.1), result.1.1.2), result.1.2),
        projectObserved cfg.setup.source root result.2)) <$> simulateQ (cells cfg root)
          ((((beaconPostH cfg.setup wire publicIndex owner ready).run owners).run environment).run before) =
      (fun result => ((((result.1.1.1, sourceRoots cfg.setup.source root before.2.1.1), result.1.1.2), result.1.2),
        projectObserved cfg.setup.source root result.2)) <$> simulateQ (cells cfg root)
          ((((beaconPostH cfg.setup wire publicIndex owner ready).run owners).run environment).run before) := by
    rw [← bind_pure_comp, ← bind_pure_comp]
    apply OracleComp.bind_congr_of_forall_mem_support
    intro actual supported
    have frame := beacon_post_frame cfg.setup wire publicIndex owner ready owners environment before actual
      (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported)
    rw [frame_source_roots cfg.setup.source root before.2 actual.2.2 frame]
  apply stable.trans
  simpa only [StateT.run_map, simulateQ_map, Functor.map_map, Prod.map_def, id_eq] using compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_completion_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_completion_kind
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_post_rooted_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_post_rooted_source
