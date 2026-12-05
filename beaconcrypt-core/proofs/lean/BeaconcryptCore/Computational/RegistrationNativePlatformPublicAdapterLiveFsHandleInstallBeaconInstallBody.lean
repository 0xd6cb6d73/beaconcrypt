-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconFrontendMap
/-! The literal successful-opening installation keeps application copying before physical installation, and preserves both established publication and refusal followed by abort. -/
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
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)

noncomputable def sourceBeaconInstall (publicIndex : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : registration.CompletedBeacon) :
    RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM
      (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State)
      (RustM (Option Pqxdh.Bytes)) :=
  match CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok copied => do
    let installed : Bool ← StateT.lift (StateT.lift
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld
        (.inr (.installBeacon owner.worldOwner
          ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
          (.known completed.kernel)))))
    if installed then
      RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
        (RegistrationNativeBeaconFrontend.updatePhase publicIndex
          (.established ⟨completed.control, completed.binding, completed.application⟩))
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.modify_quiet _)
      pure (.ok (some (TranscriptAuthParts.absSlice copied)))
    else
      RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner (.ok none : RustM (Option Pqxdh.Bytes)))
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet _ _)

omit primitives in
private theorem frontend_congr {Value : Type}
    (left right : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (same : left = right)
    (quietLeft : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet left)
    (quietRight : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet right) :
    RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend (E := E) left quietLeft =
      RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend right quietRight := by
  cases same
  rfl

omit primitives in
theorem source_beacon_install (publicIndex : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : registration.CompletedBeacon) :
    sourceBeaconInstall (n := n) (KemSK := KemSK) (E := E) publicIndex owner completed =
      RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
        (RegistrationNativePlatformBeaconFinish.install publicIndex owner completed)
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.install_quiet _ _ _) := by
  cases copied : CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | fail error =>
    have same : RegistrationNativePlatformBeaconFinish.install (n := n) (KemSK := KemSK)
        (Auxiliary := RegistrationServerRoleBackend.State) publicIndex owner completed = pure (.fail error) := by
      simp only [RegistrationNativePlatformBeaconFinish.install, copied]
    rw [frontend_congr _ _ same _ (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.pure_quiet _)]
    simp only [sourceBeaconInstall, copied]
    exact (frontend_pure _ _).symm
  | div =>
    have same : RegistrationNativePlatformBeaconFinish.install (n := n) (KemSK := KemSK)
        (Auxiliary := RegistrationServerRoleBackend.State) publicIndex owner completed = pure .div := by
      simp only [RegistrationNativePlatformBeaconFinish.install, copied]
    rw [frontend_congr _ _ same _ (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.pure_quiet _)]
    simp only [sourceBeaconInstall, copied]
    exact (frontend_pure _ _).symm
  | ok application =>
    let query : (PqxdhRecordLiftInterface.EnvEffects n).Domain := .inr (.installBeacon owner.worldOwner
      ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ (.known completed.kernel))
    let next : Bool → RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State
        (RustM (Option Pqxdh.Bytes)) := fun installed => if installed then do
      RegistrationNativeBeaconFrontend.updatePhase publicIndex
        (.established ⟨completed.control, completed.binding, completed.application⟩)
      pure (.ok (some (TranscriptAuthParts.absSlice application)))
      else RegistrationNativeBeaconFrontend.abort owner *> pure (.ok none)
    have quietNext : ∀ installed, RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet (next installed) := by
      intro installed
      cases installed with
      | false =>
        exact RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet _ _
          (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.abort_quiet _)
          (fun _ => RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.pure_quiet _)
      | true =>
        exact RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet _ _
          (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.modify_quiet _)
          (fun _ => RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.pure_quiet _)
    have same : RegistrationNativePlatformBeaconFinish.install publicIndex owner completed =
        (RegistrationNativeBeaconFrontend.effect query >>= next) := by
      simp only [RegistrationNativePlatformBeaconFinish.install, copied]
      rfl
    rw [frontend_congr _ _ same _
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet _ _
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.effect_quiet _) quietNext)]
    rw [frontend_bind _ _ (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.effect_quiet _) quietNext]
    simp only [sourceBeaconInstall, copied]
    have head :
        RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
          (RegistrationNativeBeaconFrontend.effect query)
          (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.effect_quiet _) =
        (StateT.lift (StateT.lift (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld query)) :
          RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM (n := n) (source := source)
            (E := E) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) Bool) := by
      funext owners environment
      rfl
    rw [head]
    apply bind_congr
    intro installed
    cases installed with
    | false => rfl
    | true =>
      funext owners environment
      rfl

theorem beacon_install_source (publicIndex : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed KernelH)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((beaconInstallH publicIndex owner completed).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((sourceBeaconInstall publicIndex owner
          (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.nativeCompleted
            (renderKernel cfg.setup.source root) completed)).run owners).run environment)).run
              (projectObserved cfg.setup.source root before) := by
  cases copied : CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | fail failure =>
    simp only [beaconInstallH, sourceBeaconInstall,
      RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.nativeCompleted, copied,
      StateT.run_pure, simulateQ_pure, map_pure, Prod.map_def, id_eq]
  | div =>
    simp only [beaconInstallH, sourceBeaconInstall,
      RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.nativeCompleted, copied,
      StateT.run_pure, simulateQ_pure, map_pure, Prod.map_def, id_eq]
  | ok application =>
    simp only [beaconInstallH, sourceBeaconInstall,
      RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.nativeCompleted, copied,
      StateT.run_bind, simulateQ_bind, map_bind]
    have head := beacon_install_base_source cfg index root exposed owner.worldOwner
      ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ completed.kernel
      owners environment before
    change _ = (simulateQ (observedWord cfg index root exposed)
      (((StateT.lift (StateT.lift
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld
          (.inr (.installBeacon owner.worldOwner
            ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
            (.known (renderKernel cfg.setup.source root completed.kernel)))))) :
        RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM (n := n) (source := source)
          (E := E) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) Bool).run owners).run environment)).run
        (projectObserved cfg.setup.source root before) at head
    rw [← head, bind_map_left]
    apply bind_congr
    intro actual
    cases installed : actual.1.1.1 with
    | false =>
      simp only [Prod.map_def, id_eq, installed, Bool.false_eq_true, ite_false]
      exact beacon_rejected_source cfg index root exposed owner (.ok none : RustM (Option Pqxdh.Bytes))
        actual.1.1.2 actual.1.2 actual.2
    | true =>
      simp only [Prod.map_def, id_eq, installed, ite_true]
      have compared := congrArg (fun work => (fun result =>
        ((((.ok (some (TranscriptAuthParts.absSlice application)) : RustM (Option Pqxdh.Bytes)), result.1.1.2),
          result.1.2), result.2)) <$> work)
        (beacon_phase_source cfg index root exposed publicIndex
          (.established ⟨completed.control, completed.binding, completed.application⟩)
          actual.1.1.2 actual.1.2 actual.2)
      simpa only [bind_pure_comp, StateT.run_map, simulateQ_map, Functor.map_map, Prod.map_def, id_eq] using compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.sourceBeaconInstall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.sourceBeaconInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_install
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_install_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_install_source
