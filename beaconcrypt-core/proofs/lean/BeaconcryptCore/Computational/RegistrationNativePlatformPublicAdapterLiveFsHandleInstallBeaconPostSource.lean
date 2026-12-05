-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconOpeningSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconOpeningFrames
/-! The complete post-agreement continuation joins the exact first opening to physical installation or abort. It retains the full reached World and returned local owners and journal before their final persistent commit. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Value : Type} {base : OracleSpec I}

private noncomputable def postContinuation (publicIndex : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (opened : RustM RegistrationBeaconRecordExecutor.Result) :
    RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State (RustM (Option Pqxdh.Bytes)) :=
  match opened with
  | .fail error => RegistrationNativeBeaconFrontend.abort owner *> pure (.fail error)
  | .div => RegistrationNativeBeaconFrontend.abort owner *> pure .div
  | .ok (.Err _) => RegistrationNativeBeaconFrontend.abort owner *> pure (.ok none)
  | .ok (.Ok established) => RegistrationNativePlatformBeaconFinish.install publicIndex owner established

private theorem post_quiet (publicIndex : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (opened : RustM RegistrationBeaconRecordExecutor.Result) :
    RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet
      (postContinuation (n := n) (KemSK := KemSK) publicIndex owner opened) := by
  cases opened with
  | fail error | div =>
    exact RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet _ _
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.abort_quiet _)
      (fun _ => RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.pure_quiet _)
  | ok answer =>
    cases answer with
    | Err aborted =>
      exact RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet _ _
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.abort_quiet _)
        (fun _ => RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.pure_quiet _)
    | Ok completed => exact RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.install_quiet _ _ _

private theorem post_frontend_congr
    (left right : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (same : left = right)
    (quietLeft : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet left)
    (quietRight : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet right) :
    RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend (E := E) left quietLeft =
      RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend right quietRight := by
  cases same
  rfl

variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)
variable (wire : RegistrationNativeWire.Wire)

noncomputable def sourceBeaconPost (publicIndex : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) :
    RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM (n := n) (source := source)
      (E := E) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) (RustM (Option Pqxdh.Bytes)) :=
  match ready with
  | .fail error => RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner (.fail error : RustM (Option Pqxdh.Bytes)))
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet _ _)
  | .div => RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner (.div : RustM (Option Pqxdh.Bytes)))
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet _ _)
  | .ok none => RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner (.ok none : RustM (Option Pqxdh.Bytes)))
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet _ _)
  | .ok (some ready) => do
      let opened ← simulateQ (sourceBeaconRecords cfg wire)
        (RegistrationBeaconRecordExecutor.begin
          (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.native roots ready))
      RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
        (postContinuation publicIndex owner opened) (post_quiet publicIndex owner opened)

theorem source_beacon_post (publicIndex : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) :
    sourceBeaconPost cfg wire publicIndex owner roots ready =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.post cfg.setup wire publicIndex owner roots ready := by
  cases ready with
  | fail error => rfl
  | div => rfl
  | ok value =>
    cases value with
    | none => rfl
    | some ready =>
      let agreement := RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.native roots ready
      let work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State
          (RustM RegistrationBeaconRecordExecutor.Result) := simulateQ (RegistrationNativeBeaconFrontend.record cfg.setup wire)
        (RegistrationBeaconRecordExecutor.begin agreement)
      have workQuiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work :=
        RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.simulate_quiet
        RegistrationRecordPrimitives.Spec _
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.record_quiet cfg.setup wire)
        (RegistrationBeaconRecordExecutor.begin agreement)
      have same : RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement cfg.setup wire publicIndex owner
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.restore roots (.ok (some ready))) =
          (work >>= postContinuation publicIndex owner) := rfl
      unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.post
      rw [post_frontend_congr _ _ same _
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet _ _ workQuiet (post_quiet publicIndex owner))]
      rw [frontend_bind _ _ workQuiet (post_quiet publicIndex owner)]
      rw [← source_beacon_record_program cfg wire (RegistrationBeaconRecordExecutor.begin agreement)]
      rfl

theorem beacon_post_source (publicIndex : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (kind : match ready with
      | .ok (some ready) => rootReferenceKind (before.2.1.1.roots ready.reference)
      | _ => True) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((beaconPostH cfg.setup wire publicIndex owner ready).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.post cfg.setup wire publicIndex owner
          (sourceRoots cfg.setup.source root before.2.1.1) ready).run owners).run environment)).run
            (projectObserved cfg.setup.source root before) := by
  rw [← source_beacon_post cfg wire]
  cases ready with
  | fail error =>
    exact beacon_rejected_source cfg index root exposed owner (.fail error : RustM (Option Pqxdh.Bytes))
      owners environment before
  | div => exact beacon_rejected_source cfg index root exposed owner (.div : RustM (Option Pqxdh.Bytes)) owners environment before
  | ok value =>
    cases value with
    | none => exact beacon_rejected_source cfg index root exposed owner (.ok none : RustM (Option Pqxdh.Bytes)) owners environment before
    | some ready =>
      simp only [beaconPostH, sourceBeaconPost, StateT.run_bind, simulateQ_bind, map_bind]
      rw [← opening_initial_source cfg index root exposed wire ready owners environment before kind, bind_map_left]
      apply bind_congr
      intro actual
      rcases actual with ⟨⟨⟨opened, returnedOwners⟩, returnedEnvironment⟩, current⟩
      dsimp only [renderOpenLocal, renderOpen, Prod.map, id]
      cases opened with
      | fail error =>
        exact beacon_rejected_source cfg index root exposed owner (.fail error : RustM (Option Pqxdh.Bytes))
          returnedOwners returnedEnvironment current
      | div => exact beacon_rejected_source cfg index root exposed owner (.div : RustM (Option Pqxdh.Bytes)) returnedOwners returnedEnvironment current
      | ok answer =>
        cases answer with
        | Err aborted =>
          exact beacon_rejected_source cfg index root exposed owner (.ok none : RustM (Option Pqxdh.Bytes))
            returnedOwners returnedEnvironment current
        | Ok completed =>
          dsimp only [postContinuation, RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome,
            RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.successful]
          rw [← source_beacon_install]
          exact beacon_install_source cfg index root exposed publicIndex owner completed returnedOwners returnedEnvironment current

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.sourceBeaconPost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.sourceBeaconPost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_post
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_post_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_post_source
