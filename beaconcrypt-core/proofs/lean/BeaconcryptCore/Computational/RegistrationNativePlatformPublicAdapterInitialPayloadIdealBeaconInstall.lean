-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication
/-! The actual hidden Beacon installation and abort continuation use only the corrected Finish public fields. Erasing the legitimate application reply and the stored completed application retains the complete current owner/environment and World query tree. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall
open CtxRomAuth
open PqxdhRecordLiftInterface (EnvEffects Slot)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadReceiver (CompletedPublic publicFinish)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication (selected)
variable {n : Nat} {Auxiliary : Type} {source : RegistrationNativeMldsa.Source}
variable {m : Type → Type} [Monad m] [LawfulMonad m]

omit [LawfulMonad m] in
private theorem pure_apply {S X : Type} (value : X) (before : S) :
    (pure value : StateT S m X) before = pure (value,before) := rfl
omit [LawfulMonad m] in
private theorem bind_apply {S X Y : Type} (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl
private theorem lift_apply {S X : Type} (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value,before)) <$> work := bind_pure_comp _ _
private theorem map_apply {S X Y : Type} (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before
omit [LawfulMonad m] in
private theorem modify_apply {S : Type} (changeState : S → S) (before : S) :
    (modify changeState : StateT S m Unit) before = pure ((),changeState before) := rfl

def completed (value : CompletedPublic) : registration.CompletedBeacon :=
  { control := value.1, binding := value.2.1, kernel := value.2.2, application := Slice.new U8 }

def restore : RustM (core.result.Result CompletedPublic pqxdh.BeaconAborted) → RustM RegistrationBeaconRecordExecutor.Result
  | .fail error => .fail error
  | .div => .div
  | .ok (.Err aborted) => .ok (.Err aborted)
  | .ok (.Ok value) => .ok (.Ok (completed value))

def reply : RustM (Option Pqxdh.Bytes) → RustM Bool := Functor.map Option.isSome

def observe (result : (RustM (Option Pqxdh.Bytes) × SelectedOwner source) × EnvState Auxiliary) :=
  ((reply result.1.1, selected result.1.2),result.2)

/-- Restoring only a dummy private application leaves every actual completed control, binding and consumed kernel field exact. -/
theorem restore_public (result : RustM RegistrationBeaconRecordExecutor.Result) :
    publicFinish (restore (publicFinish result)) = publicFinish result := by
  cases result with
  | fail error | div => rfl
  | ok result => cases result <;> rfl

/-- Literal hidden installation, refusal and abort factor through the public corrected Finish result; the actual source application is erased only by this observer. -/
theorem installed (environment : QueryImpl (EnvEffects n) m) (owner current : SelectedOwner source)
    (slot : Slot n) (result : RustM RegistrationBeaconRecordExecutor.Result) (before : EnvState Auxiliary) :
    observe <$> (((RegistrationNativePlatformBeaconMaterialFrontend.installed environment owner (fun _ => .hidden slot) result).run current).run before) =
      observe <$> (((RegistrationNativePlatformBeaconMaterialFrontend.installed environment owner (fun _ => .hidden slot)
        (restore (publicFinish result))).run (selected current)).run before) := by
  cases result with
  | fail error | div =>
    simp only [RegistrationNativePlatformBeaconMaterialFrontend.installed, RegistrationNativePlatformPairedBeaconService.after,
      RegistrationNativePlatformBeaconMaterialFrontend.after, RegistrationNativePlatformBeaconMaterialFrontend.abort,
      StateT.run, bind_apply, lift_apply, pure_apply, map_apply, map_pure, pure_bind,
      bind_pure_comp, Functor.map_map, Prod.map, id_eq, seqRight_eq_bind, observe, reply, restore, publicFinish,
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.selected,
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.phase_idem]
  | ok result => cases result with
    | Err aborted =>
      simp only [RegistrationNativePlatformBeaconMaterialFrontend.installed, RegistrationNativePlatformPairedBeaconService.after,
        RegistrationNativePlatformBeaconMaterialFrontend.after, RegistrationNativePlatformBeaconMaterialFrontend.abort,
        StateT.run, bind_apply, lift_apply, pure_apply, map_apply, map_pure, pure_bind,
        bind_pure_comp, Functor.map_map, Prod.map, id_eq, seqRight_eq_bind, observe, reply, restore, publicFinish,
        RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.selected,
        RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.phase_idem]
    | Ok accepted =>
      simp only [RegistrationNativePlatformBeaconMaterialFrontend.installed, RegistrationNativePlatformPairedBeaconService.after,
        StateT.run, bind_apply, lift_apply, map_apply, bind_pure_comp, bind_map_left, map_bind, Functor.map_map, Prod.map, id_eq,
        restore, publicFinish, completed]
      apply bind_congr
      intro acceptedInstall
      cases acceptedInstall <;>
        simp only [Bool.false_eq_true, ite_true, ite_false, RegistrationNativePlatformBeaconMaterialFrontend.after,
          RegistrationNativePlatformBeaconMaterialFrontend.abort, seqRight_eq_bind,
          bind_apply, lift_apply, pure_apply, modify_apply, map_apply,
          bind_pure_comp, map_pure, Functor.map_map, Prod.map, id_eq, observe, reply,
          RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.selected,
          RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.phase]
      all_goals cases current.phase <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.completed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.restore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.reply' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.observe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.observe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.restore_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.restore_public

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.installed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.installed
