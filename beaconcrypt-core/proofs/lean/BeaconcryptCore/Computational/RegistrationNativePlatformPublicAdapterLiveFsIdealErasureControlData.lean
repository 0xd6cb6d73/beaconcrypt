-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureOpeningRun

/-! Exact returned data for the already proved actual typed installation and charged abort retains every reached view and detached publication. The existing after-opening AST is query-free by equality, so its same joint local law lifts through any actual handler without a new frame or source certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual canonical typed installation's Bool and complete reached view, including original refresh and current mask. -/
noncomputable def controlInstallData (direction : Direction) (position owner : Nat)
    (shell : BeaconShell) (kernel : Kernel) (before : SlotViewType n source P KemSK) :=
  let installed := installBeaconKernel owner shell kernel before.1.1.1.world.world
  let after := refreshViewedServer (source := source) direction position
    {before.1.1.1 with world := {before.1.1.1.world with world := installed.2}} before.1.1
  (installed.1, maskViewedSlot (source := source) (commitViewedNative (source := source) after before))

/-- The actual charged advance keeps its administrative bill before the same complete capability result and current mask. -/
def controlAdvanceData (owner : Nat) (phase : InactivePhase) (before : SlotViewType n source P KemSK) :=
  let charged := chargeViewedSlotKind (source := source) .administrative before
  let advanced := advanceRecord owner phase charged.1.1.1.world.world
  let after := replaceViewedServer (source := source)
    {charged.1.1.1 with world := {charged.1.1.1.world with world := advanced.2}} charged.1.1
  (advanced.1, maskViewedSlot (source := source) (commitViewedNative (source := source) after charged))

/-- The existing exact typed-install AST is pure of these SAME original returned data. -/
theorem erased_install_data (direction : Direction) (position owner : Nat)
    (shell : BeaconShell) (kernel : Kernel) (before : SlotViewType n source P KemSK) :
    (erasedInstallWord (source := source) direction position owner shell kernel).run before =
      pure (controlInstallData (source := source) direction position owner shell kernel before) := rfl

/-- The existing exact charged-abort AST is pure of these SAME original returned data. -/
theorem erased_advance_data (owner : Nat) (phase : InactivePhase) (before : SlotViewType n source P KemSK) :
    (erasedAdvanceWord (source := source) owner phase).run before =
      pure (controlAdvanceData (source := source) owner phase before) := by
  simp only [erasedAdvanceWord, erasedAdvanceRaw, StateT.run, map_pure]
  rfl

/-- Full rejection data retains its original reply, detached locals and observations over the actual reached charged abort. -/
def controlRejectedData {A : Type} (owner : Nat) (reply : A)
    (owners : List (OwnerViewType n source P)) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × SlotViewType n source P KemSK) :=
  (((reply, owners), environment), (before.1, (controlAdvanceData (source := source) owner .aborted before.2).2))

/-- Full installation/publication data keeps the original refusal abort FROM the reached installation state. -/
noncomputable def controlInstallContinuationData (direction : Direction) (position index owner : Nat)
    (control : pqxdh.BeaconEstablished) (binding : session.SessionBinding) (kernel : Kernel)
    (application : Slice U8 ⊕ Nat) (owners : List (OwnerViewType n source P)) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × SlotViewType n source P KemSK) :=
  let shell : BeaconShell := ⟨binding.assigned_key_id, control, binding.associated_data⟩
  let physical := installBeaconKernel owner shell kernel before.2.1.1.1.world.world
  let after := {before.2.1.1.1 with world := {before.2.1.1.1.world with world := physical.2}}
  let installed := controlInstallData (source := source) direction position owner shell kernel before.2
  let refreshed := refreshProjectedOwners (source := source) direction position after owners
  if installed.1 then
    ((((.ok (some (applicationReplyView application)) : RustM (Option (Pqxdh.Bytes ⊕ Nat))),
      publishProjectedOwners (n := n) (source := source) (P := P) index control binding application refreshed), environment),
      (before.1, installed.2))
  else
    ((((.ok none : RustM (Option (Pqxdh.Bytes ⊕ Nat))), refreshed), environment),
      (before.1, (controlAdvanceData (source := source) owner .aborted installed.2).2))

/-- Every original after-opening branch retains its exact data without executing an oracle query. -/
noncomputable def controlAfterOpeningData (direction : Direction) (position index owner : Nat)
    (opened : RustM (core.result.Result
      (pqxdh.BeaconEstablished × session.SessionBinding × Kernel × (Slice U8 ⊕ Nat)) pqxdh.BeaconAborted))
    (owners : List (OwnerViewType n source P)) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × SlotViewType n source P KemSK) :=
  match opened with
  | .fail error => controlRejectedData (source := source) owner (.fail error : RustM (Option (Pqxdh.Bytes ⊕ Nat))) owners environment before
  | .div => controlRejectedData (source := source) owner (.div : RustM (Option (Pqxdh.Bytes ⊕ Nat))) owners environment before
  | .ok (.Err _) => controlRejectedData (source := source) owner (.ok none : RustM (Option (Pqxdh.Bytes ⊕ Nat))) owners environment before
  | .ok (.Ok completed) => controlInstallContinuationData (source := source) direction position index owner
      completed.1 completed.2.1 completed.2.2.1 completed.2.2.2 owners environment before

/-- Literal equality to pure returned data closes the query-free claim, including the actual reached-installation refusal branch. -/
theorem erased_after_opening_data (direction : Direction) (position index owner : Nat)
    (opened : RustM (core.result.Result
      (pqxdh.BeaconEstablished × session.SessionBinding × Kernel × (Slice U8 ⊕ Nat)) pqxdh.BeaconAborted))
    (owners : List (OwnerViewType n source P)) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × SlotViewType n source P KemSK) :
    erasedAfterOpening direction position index owner opened owners environment before =
      pure (controlAfterOpeningData (source := source) direction position index owner opened owners environment before) := by
  cases opened with
  | fail error =>
    simp only [erasedAfterOpening, erasedRejectedLocals, erased_advance_data, map_pure]
    rfl
  | div =>
    simp only [erasedAfterOpening, erasedRejectedLocals, erased_advance_data, map_pure]
    rfl
  | ok outcome => cases outcome with
    | Err aborted =>
      simp only [erasedAfterOpening, erasedRejectedLocals, erased_advance_data, map_pure]
      rfl
    | Ok completed =>
      simp only [erasedAfterOpening, controlAfterOpeningData, erasedInstallContinuation,
        controlInstallContinuationData, erased_install_data, pure_bind]
      split
      · rfl
      · simp only [erased_advance_data, pure_bind]

/-- The actual after-opening joint law lifts through the supplied handler on one SAME result and retains its state verbatim; local owner/address conditions remain for internal Finish discharge. -/
theorem after_opening_handler_data {S : Type} (handler : QueryImpl ServiceSpec (StateT S ProbComp))
    (replay : S) (direction : Direction) (position index : Nat)
    (saved current : RegistrationNativeBeaconFrontend.Owner source)
    (owners : RegistrationNativeBeaconFrontend.State source) (found : owners[index]? = some current)
    (address : current.worldOwner = saved.worldOwner) (opened : FinishOpened) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    Prod.map (projectFinishApplication direction position (openingErase direction position opened)) id <$>
      (simulateQ handler ((((afterOpening index saved opened).run owners).run environment).run before)).run replay =
      pure (controlAfterOpeningData (source := source) direction position index saved.worldOwner
        (openingInstallView direction position opened) (projectedOwners direction position before.2.1.1 owners)
        environment (before.1, slotView direction position before.2), replay) := by
  have map_eta {A B E F : Type} (left : A → E) (right : B → F) :
      Prod.map left right = (fun result => (left result.1, right result.2)) := by
    funext result
    cases result
    rfl
  have law := after_opening_view direction position index saved current owners found address opened environment before
  rw [erased_after_opening_data] at law
  have lifted := congrArg (fun work => (simulateQ handler work).run replay) law
  simpa only [simulateQ_map, simulateQ_pure, StateT.run_map, StateT.run_pure, map_eta, id_eq] using lifted

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.controlInstallData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.controlInstallData
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.controlAdvanceData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.controlAdvanceData
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_install_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_install_data
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_advance_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_advance_data
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.controlRejectedData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.controlRejectedData
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.controlInstallContinuationData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.controlInstallContinuationData
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.controlAfterOpeningData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.controlAfterOpeningData
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_after_opening_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_after_opening_data
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_opening_handler_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_opening_handler_data

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_after_opening_data includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_advance_data]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_opening_handler_data includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_opening_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_after_opening_data]
