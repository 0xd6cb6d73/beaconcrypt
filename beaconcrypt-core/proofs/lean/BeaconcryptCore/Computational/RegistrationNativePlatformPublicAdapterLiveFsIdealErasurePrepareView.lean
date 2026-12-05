-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureFinishAuth

/-! The original outer Finish preparation selects its saved active owner from the kept entering list, retains every Rust/phase/refusal branch and composes the actual authentication and charged rejection views. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface PqxdhKemIndCca
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual rejected branch keeps its original reply while executing the real projected physical abort. -/
noncomputable def erasedFinishRejected {A : Type}
    (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A) : FinishViewM n source P KemSK A :=
  fun owners environment before =>
    (fun result => (((reply, owners), environment), (before.1, result.2))) <$>
      (erasedAdvanceWord (source := source) owner.worldOwner .aborted).run before.2

/-- Actual rejection factors from the entering kept locals without an owner/address or phase premise. -/
theorem finish_rejected_view {A : Type} (direction : Direction) (position : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    projectFinishLocals direction position <$>
      ((((rejectedBase owner reply).run owners).run environment).run before) =
    ((((erasedFinishRejected owner reply).run (projectedOwners direction position before.2.1.1 owners)).run environment).run
      (before.1, slotView direction position before.2)) :=
  rejected_local_view direction position owner reply owners environment before

/-- The stored-phase write-back on the kept owner views: the current entry at `index` gets the view of the saved phase with every other coordinate kept. -/
def finishRestoredOwners (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (owners : List (OwnerViewType n source P)) : List (OwnerViewType n source P) :=
  match owners[index]? with
  | none => owners
  | some owner => owners.set index (owner.1, owner.2.1, owner.2.2.1, owner.2.2.2.1,
      owner.2.2.2.2.1, owner.2.2.2.2.2.1, owner.2.2.2.2.2.2.1, beaconPhaseView false phase,
      owner.2.2.2.2.2.2.2.2)

/-- An unfinished saved phase has the same view under every erasure flag, so the write-back commutes with the owner projection. -/
theorem projected_owners_restored (direction : Direction) (position : Nat)
    (before : Native n source P) (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (unfinished : ∀ completed, phase ≠ .established completed)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    projectedOwners direction position before (finishPhaseOwners index phase owners) =
      finishRestoredOwners index phase (projectedOwners direction position before owners) := by
  unfold finishPhaseOwners finishRestoredOwners projectedOwners
  rw [List.getElem?_map]
  cases selected : owners[index]? with
  | none => simp only [Option.map_none]
  | some current =>
      simp only [Option.map_some, List.map_set]
      simp only [beaconOwnerView]
      rw [unfinished_phase_view phase unfinished _ false]

/-- A pre-verification rejection on the kept views: the reply is returned and the saved phase is written back, with no World effect. -/
noncomputable def erasedFinishRestored {A : Type} (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A) : FinishViewM n source P KemSK A :=
  fun owners environment before => pure (((reply, finishRestoredOwners index owner.phase owners), environment), before)

/-- The actual stored-phase write-back factors from the entering kept locals when the saved phase is unfinished. -/
theorem finish_restored_view {A : Type} (direction : Direction) (position : Nat) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A)
    (unfinished : ∀ completed, owner.phase ≠ .established completed)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    projectFinishLocals direction position <$>
      ((((restoredBase index owner reply).run owners).run environment).run before) =
    ((((erasedFinishRestored index owner reply).run (projectedOwners direction position before.2.1.1 owners)).run environment).run
      (before.1, slotView direction position before.2)) := by
  rw [restored_base_run, map_pure]
  change pure (projectFinishLocals direction position
      (((reply, finishPhaseOwners index owner.phase owners), environment), before)) = _
  simp only [projectFinishLocals, projected_owners_restored direction position before.2.1.1 index owner.phase unfinished owners]
  rfl

/-- Preserve the actual Rust authentication result: every failure, divergence and post-verification abort aborts physically, a pre-verification rejection writes the saved phase back, and success keeps the same saved active owner. -/
noncomputable def erasedFinishChoice (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    FinishViewM n source P KemSK (Prepared source) :=
  match reply with
  | .fail error => Prepared.finished <$> erasedFinishRejected owner (.fail error : RustM (Option Pqxdh.Bytes))
  | .div => Prepared.finished <$> erasedFinishRejected owner (.div : RustM (Option Pqxdh.Bytes))
  | .ok (.Err (.Rejected _)) => Prepared.finished <$> erasedFinishRestored index owner (.ok none : RustM (Option Pqxdh.Bytes))
  | .ok (.Err (.Aborted _)) => Prepared.finished <$> erasedFinishRejected owner (.ok none : RustM (Option Pqxdh.Bytes))
  | .ok (.Ok authenticated) => pure (.authenticated owner oneTime authenticated)

/-- Actual prepareChoice projects the SAME reached branch and locals, including charged rejection and, for an unfinished saved phase, the stored-phase write-back. -/
theorem finish_choice_view (direction : Direction) (position : Nat) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (unfinished : ∀ completed, owner.phase ≠ .established completed)
    (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    projectFinishLocals direction position <$>
      ((((prepareChoice index owner oneTime reply).run owners).run environment).run before) =
    ((((erasedFinishChoice index owner oneTime reply).run (projectedOwners direction position before.2.1.1 owners)).run environment).run
      (before.1, slotView direction position before.2)) := by
  let change := fun result : ((RustM (Option Pqxdh.Bytes) × List (OwnerViewType n source P)) × Env) × ObservedViewType n source P KemSK =>
    ((((Prepared.finished result.1.1.1 : Prepared source), result.1.1.2), result.1.2), result.2)
  cases reply with
  | fail error =>
      have actual := congrArg (fun work => change <$> work)
        (finish_rejected_view direction position owner (.fail error : RustM (Option Pqxdh.Bytes)) owners environment before)
      simpa only [prepareChoice, erasedFinishChoice, StateT.run_map, Functor.map_map, change, projectFinishLocals] using actual
  | div =>
      have actual := congrArg (fun work => change <$> work)
        (finish_rejected_view direction position owner (.div : RustM (Option Pqxdh.Bytes)) owners environment before)
      simpa only [prepareChoice, erasedFinishChoice, StateT.run_map, Functor.map_map, change, projectFinishLocals] using actual
  | ok value =>
      cases value with
      | Err error =>
          cases error with
          | Rejected _ =>
              have actual := congrArg (fun work => change <$> work)
                (finish_restored_view direction position index owner (.ok none : RustM (Option Pqxdh.Bytes)) unfinished
                  owners environment before)
              simpa only [prepareChoice, erasedFinishChoice, StateT.run_map, Functor.map_map, change, projectFinishLocals] using actual
          | Aborted _ =>
              have actual := congrArg (fun work => change <$> work)
                (finish_rejected_view direction position owner (.ok none : RustM (Option Pqxdh.Bytes)) owners environment before)
              simpa only [prepareChoice, erasedFinishChoice, StateT.run_map, Functor.map_map, change, projectFinishLocals] using actual
      | Ok authenticated => rfl

/-- Original active preparation from its projected list executes the same begin program and exact reached choice. -/
noncomputable def erasedFinishActive {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    FinishViewM n source P KemSK (Prepared source) := fun owners environment before => do
  let actual ← ((((simulateQ (erasedFinishAuthentication setup)
    (RegistrationResponseExecutor.begin pending (match packet with | none => .None | some value => .Some value))).run
      (finishAbortOwners index aborted owners)).run environment).run before)
  ((((erasedFinishChoice index owner oneTime actual.1.1.1).run actual.1.1.2).run actual.1.2).run actual.2)

/-- The complete active prefix uses the one actual authentication result and the same reached local/Word state. -/
theorem finish_active_view {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (direction : Direction) (position index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (unfinished : ∀ completed, owner.phase ≠ .established completed)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    projectFinishLocals direction position <$>
      ((((prepareActive setup index owner oneTime pending aborted packet).run owners).run environment).run before) =
    ((((erasedFinishActive setup index owner oneTime pending aborted packet).run
      (projectedOwners direction position before.2.1.1 owners)).run environment).run
      (before.1, slotView direction position before.2)) := by
  let nextStep := fun result : ((RustM RegistrationResponseExecutor.ResponseResult × List (OwnerViewType n source P)) × Env) × ObservedViewType n source P KemSK =>
    ((((erasedFinishChoice index owner oneTime result.1.1.1).run result.1.1.2).run result.1.2).run result.2)
  have lifted := congrArg (fun work => work >>= nextStep)
    (finish_prepare_authentication_view setup direction position index pending aborted packet owners environment before)
  calc
    _ = (projectFinishLocals direction position <$>
        ((((prepareAuthentication setup index pending aborted packet).run owners).run environment).run before)) >>= nextStep := by
      rw [prepareActive, beacon_bind_run]
      simp only [map_bind, bind_map_left]
      apply bind_congr_of_forall_mem_support
      intro result supported
      exact finish_choice_view direction position index owner oneTime unfinished result.1.1.1 result.1.1.2 result.1.2 result.2
    _ = _ := by
      exact lifted

/-- The selected active owner is retained verbatim: only established applications can be erased. -/
theorem finish_active_owner_exact (direction : Direction) (position : Nat)
    (before : Native n source P) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (active : owner.phase = .initSent pending oneTime) :
    disclosureOwner (n := n) (source := source) (P := P) (beaconOwnerView direction position before owner) = owner := by
  cases owner
  cases active
  rfl

/-- The original entering index/phase selection reconstructed only from the kept owner list; an erased established suffix always takes the original refusal branch. -/
noncomputable def erasedFinishPrepare {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (packet : Option registration.ResponsePacket) : FinishViewM n source P KemSK (Prepared source) :=
  fun owners environment before =>
    match owners[index]? with
    | none => pure (((.finished (.ok none), owners), environment), before)
    | some owner => match owner.2.2.2.2.2.2.2.1 with
      | .inl (.initSent pending oneTime) => match pending.aborted_state with
        | .fail error => pure (((.finished (.fail error), owners), environment), before)
        | .div => pure (((.finished .div, owners), environment), before)
        | .ok aborted => ((((erasedFinishActive setup index
            (disclosureOwner (n := n) (source := source) (P := P) owner) oneTime pending aborted packet).run owners).run environment).run before)
      | _ => pure (((.finished (.ok none), owners), environment), before)

/-- Complete original prepare factors through the entering kept locals for every index, owner phase, packet and Rust branch. -/
theorem finish_prepare_view {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (direction : Direction) (position index : Nat)
    (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    projectFinishLocals direction position <$>
      ((((prepare setup index packet).run owners).run environment).run before) =
    ((((erasedFinishPrepare setup index packet).run
      (projectedOwners direction position before.2.1.1 owners)).run environment).run
      (before.1, slotView direction position before.2)) := by
  rw [finish_prepare_run]
  unfold erasedFinishPrepare
  simp only [StateT.run]
  simp only [projectedOwners, List.getElem?_map]
  cases selected : owners[index]? with
  | none => rfl
  | some owner =>
    simp only [Option.map_some]
    cases phase : owner.phase with
    | fresh => simp only [beaconOwnerView, phase, beaconPhaseView]; rfl
    | freshWithCoins oneTime => simp only [beaconOwnerView, phase, beaconPhaseView]; rfl
    | aborted control => simp only [beaconOwnerView, phase, beaconPhaseView]; rfl
    | established completed =>
      simp only [beaconOwnerView, phase, beaconPhaseView]
      cases eraseCompletedFor direction position before.2.1.1 owner <;> rfl
    | initSent pending oneTime =>
      have saved := finish_active_owner_exact direction position before.2.1.1 owner pending oneTime phase
      simp only [beaconOwnerView, phase, beaconPhaseView] at saved ⊢
      cases aborted : pending.aborted_state with
      | fail error => rfl
      | div => rfl
      | ok value =>
        rw [saved]
        exact finish_active_view setup direction position index owner oneTime
          (by rw [phase]; intro completed same; cases same) pending value packet owners environment before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishRejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishRejected
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_rejected_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_rejected_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishChoice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishChoice
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_choice_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_choice_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishActive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishActive
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_active_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_active_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_active_owner_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_active_owner_exact
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishPrepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishPrepare
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_choice_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_rejected_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_active_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_authentication_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_choice_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_active_owner_exact,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_active_view]
