-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRejection
/-! Compose the same actual typed installation with its detached publication or reached-state abort. Completion applications and replies use the exact raw-or-length carrier selected by the installed kernel and challenge site. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The selected initial completion is recognized from the same actual completed kernel. -/
def completionErase (direction : Direction) (position : Nat) (kernel : Kernel) : Bool :=
  if initialSite direction position then initialReceiveLineage kernel else false

/-- The actual typed installation's complete reached Word state. -/
def installWordState (index : Nat) (shell : BeaconShell) (kernel : Kernel) (before : State n source P KemSK) :
    State n source P KemSK :=
  maskCurrentSlotState (replaceRecord (installBeaconKernel index shell kernel before.1.1.server.world.world).2 before)

/-- Canonical installation retains the original Bool and the same complete projected reached state. -/
theorem erased_install_exact (direction : Direction) (position : Nat) (before : State n source P KemSK)
    (index : Nat) (shell : BeaconShell) (kernel : Kernel) :
    (erasedInstallWord (source := source) direction position index shell kernel).run (slotView direction position before) =
      pure ((installBeaconKernel index shell kernel before.1.1.server.world.world).1,
        slotView direction position (installWordState index shell kernel before)) := by
  have same := install_word_view direction position before index shell kernel
  rw [install_word_run, map_pure] at same
  exact same.symm

/-- The real installer refreshes detached views using the same physical table before its harmless current mask. -/
theorem projected_owners_install_word (direction : Direction) (position : Nat) (before : State n source P KemSK)
    (owners : RegistrationNativeBeaconFrontend.State source) (index : Nat) (shell : BeaconShell) (kernel : Kernel) :
    projectedOwners direction position (installWordState index shell kernel before).1.1 owners =
      refreshProjectedOwners (source := source) direction position
        {before.1.1.server with world := {before.1.1.server.world with world :=
          (installBeaconKernel index shell kernel before.1.1.server.world.world).2}}
        (projectedOwners direction position before.1.1 owners) := by
  change projectedOwners direction position (maskNative {before.1.1 with server :=
    {before.1.1.server with world := {before.1.1.server.world with world :=
      (installBeaconKernel index shell kernel before.1.1.server.world.world).2}}}) owners = _
  rw [projected_owners_mask]
  exact projected_owners_install direction position before.1.1 owners index shell kernel

/-- All sites use the same actual current physical address; an unselected completion retains its raw application. -/
theorem projected_installed_publication (direction : Direction) (position : Nat) (before : Native n source P)
    (owners : RegistrationNativeBeaconFrontend.State source) (index : Nat)
    (saved current : RegistrationNativeBeaconFrontend.Owner source) (found : owners[index]? = some current)
    (address : current.worldOwner = saved.worldOwner) (shell : BeaconShell)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (success : (installBeaconKernel saved.worldOwner shell completed.kernel before.server.world.world).1 = true) :
    let reached := {before with server := {before.server with world :=
      {before.server.world with world := (installBeaconKernel saved.worldOwner shell completed.kernel before.server.world.world).2}}}
    projectedOwners direction position reached (publishCompleted index completed owners) =
      publishProjectedOwners (n := n) (source := source) (P := P) index completed.control completed.binding
        (applicationView (completionErase direction position completed.kernel) completed.application)
        (projectedOwners direction position reached owners) := by
  let reached : Native n source P := {before with server := {before.server with world :=
    {before.server.world with world := (installBeaconKernel saved.worldOwner shell completed.kernel before.server.world.world).2}}}
  have actualSuccess : (installBeaconKernel current.worldOwner shell completed.kernel before.server.world.world).1 = true := by
    rw [address]
    exact success
  have selected : viewedEraseAt (source := source) direction position index
      (nativeView direction position {reached with beacons := owners}) = completionErase direction position completed.kernel := by
    rw [viewedEraseAt_nativeView]
    simp only [found]
    have same := erase_completed_installed_at direction position before current shell completed.kernel actualSuccess
    rw [address] at same
    exact same
  have actual := projected_owners_publish direction position reached owners index completed
  rw [selected] at actual
  exact actual

/-- Project the actual application reply beside its same full reached local/Word state. -/
def projectFinishApplication (direction : Direction) (position : Nat) (erase : Bool)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)) :=
  let projected := projectFinishLocals direction position result
  (((finishReplyView erase projected.1.1.1, projected.1.1.2), projected.1.2), projected.2)

/-- The canonical continuation keeps one actual install, then publishes or aborts from its same reached state. -/
noncomputable def erasedInstallContinuation (direction : Direction) (position index owner : Nat)
    (control : pqxdh.BeaconEstablished) (binding : session.SessionBinding) (kernel : Kernel)
    (application : Slice U8 ⊕ Nat) (owners : List (OwnerViewType n source P)) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × SlotViewType n source P KemSK) := do
  let shell : BeaconShell := ⟨binding.assigned_key_id, control, binding.associated_data⟩
  let physical := installBeaconKernel owner shell kernel before.2.1.1.1.world.world
  let after := {before.2.1.1.1 with world := {before.2.1.1.1.world with world := physical.2}}
  let installed ← (erasedInstallWord (source := source) direction position owner shell kernel).run before.2
  let refreshed := refreshProjectedOwners (source := source) direction position after owners
  if installed.1 then
    pure ((((.ok (some (applicationReplyView application)) : RustM (Option (Pqxdh.Bytes ⊕ Nat))),
      publishProjectedOwners (n := n) (source := source) (P := P) index control binding application refreshed), environment),
      (before.1, installed.2))
  else
    let aborted ← (erasedAdvanceWord (source := source) owner .aborted).run installed.2
    pure ((((.ok none : RustM (Option (Pqxdh.Bytes ⊕ Nat))), refreshed), environment), (before.1, aborted.2))

/-- The actual installed/current-masked Word state uses the same successful detached publication carrier. -/
theorem projected_installed_publication_word (direction : Direction) (position : Nat) (before : State n source P KemSK)
    (owners : RegistrationNativeBeaconFrontend.State source) (index : Nat)
    (saved current : RegistrationNativeBeaconFrontend.Owner source) (found : owners[index]? = some current)
    (address : current.worldOwner = saved.worldOwner) (shell : BeaconShell)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (success : (installBeaconKernel saved.worldOwner shell completed.kernel before.1.1.server.world.world).1 = true) :
    projectedOwners direction position (installWordState saved.worldOwner shell completed.kernel before).1.1
        (publishCompleted index completed owners) =
      publishProjectedOwners (n := n) (source := source) (P := P) index completed.control completed.binding
        (applicationView (completionErase direction position completed.kernel) completed.application)
        (refreshProjectedOwners (source := source) direction position
          {before.1.1.server with world := {before.1.1.server.world with world :=
            (installBeaconKernel saved.worldOwner shell completed.kernel before.1.1.server.world.world).2}}
          (projectedOwners direction position before.1.1 owners)) := by
  rw [← projected_owners_install_word direction position before owners saved.worldOwner shell completed.kernel]
  change projectedOwners direction position (maskNative {before.1.1 with server :=
    {before.1.1.server with world := {before.1.1.server.world with world :=
      (installBeaconKernel saved.worldOwner shell completed.kernel before.1.1.server.world.world).2}}})
      (publishCompleted index completed owners) =
    publishProjectedOwners (n := n) (source := source) (P := P) index completed.control completed.binding
      (applicationView (completionErase direction position completed.kernel) completed.application)
      (projectedOwners direction position (maskNative {before.1.1 with server :=
        {before.1.1.server with world := {before.1.1.server.world with world :=
          (installBeaconKernel saved.worldOwner shell completed.kernel before.1.1.server.world.world).2}}}) owners)
  rw [projected_owners_mask, projected_owners_mask]
  exact projected_installed_publication direction position before.1.1 owners index saved current found address shell completed success

/-- The actual full local installation continuation preserves its original reply/full projected state using only the actual saved physical address. -/
theorem install_continuation_view (direction : Direction) (position index : Nat)
    (saved current : RegistrationNativeBeaconFrontend.Owner source)
    (owners : RegistrationNativeBeaconFrontend.State source) (found : owners[index]? = some current)
    (address : current.worldOwner = saved.worldOwner)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    projectFinishApplication direction position (completionErase direction position completed.kernel) <$>
        ((((installContinuation index saved completed).run owners).run environment).run before) =
      erasedInstallContinuation direction position index saved.worldOwner completed.control completed.binding completed.kernel
        (applicationView (completionErase direction position completed.kernel) completed.application)
        (projectedOwners direction position before.2.1.1 owners) environment
        (before.1, slotView direction position before.2) := by
  rw [install_continuation_run]
  unfold erasedInstallContinuation
  simp only [erased_install_exact, pure_bind]
  by_cases success : (installBeaconKernel saved.worldOwner
    (⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ : BeaconShell)
      completed.kernel before.2.1.1.server.world.world).1 = true
  · simp only [success, ite_true, map_pure, projectFinishApplication, projectFinishLocals,
      finish_reply_application]
    exact congrArg (fun actual : List (OwnerViewType n source P) =>
      (pure ((((.ok (some (applicationReplyView
        (applicationView (completionErase direction position completed.kernel) completed.application))) :
          RustM (Option (Pqxdh.Bytes ⊕ Nat))), actual), environment),
        (before.1, slotView direction position (installWordState saved.worldOwner
          ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ completed.kernel before.2))) :
        OracleComp ServiceSpec _))
      (projected_installed_publication_word direction position before.2 owners index saved current found address _ completed success)
  · simp only [success, Bool.false_eq_true, ite_false, erased_advance_exact, advance_word_exact, map_pure, pure_bind,
      projectFinishApplication, projectFinishLocals, finishReplyView, Option.map_none,
      projected_owners_advance_word]
    exact congrArg (fun actual : List (OwnerViewType n source P) =>
      (pure ((((.ok none : RustM (Option (Pqxdh.Bytes ⊕ Nat))), actual), environment),
        (before.1, slotView direction position (advanceWordState saved.worldOwner .aborted
          (installWordState saved.worldOwner
            ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ completed.kernel before.2)))) :
        OracleComp ServiceSpec _))
      (projected_owners_install_word direction position before.2 owners saved.worldOwner
        ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ completed.kernel)

/-- Rejection on projected locals retains its same actual abort computation and supplied reply. -/
noncomputable def erasedRejectedLocals {A : Type} (owner : Nat) (reply : A)
    (owners : List (OwnerViewType n source P)) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × SlotViewType n source P KemSK) :=
  (fun result => (((reply, owners), environment), (before.1, result.2))) <$>
    (erasedAdvanceWord (source := source) owner .aborted).run before.2

/-- The actual rejected application callback uses the original reply's exact projected carrier. -/
theorem rejected_application_view (direction : Direction) (position : Nat) (erase : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : RustM (Option Pqxdh.Bytes))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    projectFinishApplication direction position erase <$>
        ((((rejectedBase owner reply).run owners).run environment).run before) =
      erasedRejectedLocals owner.worldOwner (finishReplyView erase reply)
        (projectedOwners direction position before.2.1.1 owners) environment
        (before.1, slotView direction position before.2) := by
  unfold erasedRejectedLocals
  rw [erased_advance_exact]
  change projectFinishApplication direction position erase <$>
    ((fun result => (((reply, owners), environment), (before.1, result.2))) <$>
      (World.maskedQueries (.inr (.advanceOwner owner.worldOwner .aborted))).run before.2) = _
  rw [advance_word_exact]
  simp only [map_pure, projectFinishApplication, projectFinishLocals, projected_owners_advance_word]

/-- The successful completion view retains all control, binding and kernel fields beside its exact application carrier. -/
def completedInstallView (direction : Direction) (position : Nat)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) :=
  (completed.control, completed.binding, completed.kernel,
    applicationView (completionErase direction position completed.kernel) completed.application)

/-- Preserve every original Rust/error outcome and only project the successful completion's application. -/
def openingInstallView (direction : Direction) (position : Nat)
    (opened : RustM (core.result.Result (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
      pqxdh.BeaconAborted)) : RustM (core.result.Result
        (pqxdh.BeaconEstablished × session.SessionBinding × Kernel × (Slice U8 ⊕ Nat)) pqxdh.BeaconAborted) :=
  match opened with
  | .fail error => .fail error
  | .div => .div
  | .ok (.Err aborted) => .ok (.Err aborted)
  | .ok (.Ok completed) => .ok (.Ok (completedInstallView direction position completed))

/-- Only an actual completed kernel selects a potentially hidden successful application reply. -/
def openingErase (direction : Direction) (position : Nat)
    (opened : RustM (core.result.Result (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
      pqxdh.BeaconAborted)) : Bool :=
  match opened with
  | .ok (.Ok completed) => completionErase direction position completed.kernel
  | _ => false

/-- The complete original after-opening branch uses one same-state publication or real rejection. -/
noncomputable def erasedAfterOpening (direction : Direction) (position index owner : Nat)
    (opened : RustM (core.result.Result
      (pqxdh.BeaconEstablished × session.SessionBinding × Kernel × (Slice U8 ⊕ Nat)) pqxdh.BeaconAborted))
    (owners : List (OwnerViewType n source P)) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × SlotViewType n source P KemSK) :=
  match opened with
  | .fail error => erasedRejectedLocals owner (.fail error : RustM (Option (Pqxdh.Bytes ⊕ Nat))) owners environment before
  | .div => erasedRejectedLocals owner (.div : RustM (Option (Pqxdh.Bytes ⊕ Nat))) owners environment before
  | .ok (.Err _) => erasedRejectedLocals owner (.ok none : RustM (Option (Pqxdh.Bytes ⊕ Nat))) owners environment before
  | .ok (.Ok completed) => erasedInstallContinuation direction position index owner
      completed.1 completed.2.1 completed.2.2.1 completed.2.2.2 owners environment before

/-- Every actual after-opening outcome retains its same joint reply and full reached local/Word state. -/
theorem after_opening_view (direction : Direction) (position index : Nat)
    (saved current : RegistrationNativeBeaconFrontend.Owner source)
    (owners : RegistrationNativeBeaconFrontend.State source) (found : owners[index]? = some current)
    (address : current.worldOwner = saved.worldOwner)
    (opened : RustM (core.result.Result (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
      pqxdh.BeaconAborted)) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    projectFinishApplication direction position (openingErase direction position opened) <$>
        ((((afterOpening index saved opened).run owners).run environment).run before) =
      erasedAfterOpening direction position index saved.worldOwner (openingInstallView direction position opened)
        (projectedOwners direction position before.2.1.1 owners) environment
        (before.1, slotView direction position before.2) := by
  cases opened with
  | fail error => exact rejected_application_view direction position false saved (.fail error) owners environment before
  | div => exact rejected_application_view direction position false saved .div owners environment before
  | ok outcome => cases outcome with
    | Err aborted => exact rejected_application_view direction position false saved (.ok none) owners environment before
    | Ok completed => exact install_continuation_view direction position index saved current owners found address completed environment before


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.completionErase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.completionErase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.installWordState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.installWordState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_install_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_install_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_install_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_install_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_installed_publication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_installed_publication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectFinishApplication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectFinishApplication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInstallContinuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInstallContinuation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_installed_publication_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_installed_publication_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_continuation_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_continuation_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRejectedLocals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRejectedLocals

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.rejected_application_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.rejected_application_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.completedInstallView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.completedInstallView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.openingInstallView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.openingInstallView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.openingErase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.openingErase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAfterOpening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAfterOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_opening_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_opening_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_continuation_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_continuation_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_installed_publication_word,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_install_word]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_opening_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_continuation_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.rejected_application_view]
