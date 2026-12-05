-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorOpening

/-! Original Finish preparation and post-opening control retain every refusal, verification, copy, opening and installation outcome. Actual local phase updates and reached lower callbacks supply the Server floor internally; no caller query/source/callback/frame or positive-Beacon-kernel certificate is needed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinishControl
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A B : Type} {base : OracleSpec I}

private def Safe (work : Component.InitialOpening.BeaconM n source P KemSK A) : Prop :=
  ∀ owners environment before, ServerFloorH before.2.1.1 →
    ∀ result ∈ support (((work.run owners).run environment).run before), ServerFloorH result.2.2.1.1

private theorem safe_pure (value : A) : Safe (pure value : Component.InitialOpening.BeaconM n source P KemSK A) := by
  intro owners environment before held result reached
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact held

private theorem safe_get : Safe (get : Component.InitialOpening.BeaconM n source P KemSK (RegistrationNativeBeaconFrontend.State source)) := by
  intro owners environment before held result reached
  change result ∈ support (pure (((owners, owners), environment), before) : OracleComp ServiceSpec _) at reached
  simp only [support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact held

private theorem safe_bind (work : Component.InitialOpening.BeaconM n source P KemSK A)
    (next : A → Component.InitialOpening.BeaconM n source P KemSK B)
    (body : Safe work) (tail : ∀ value, Safe (next value)) : Safe (work >>= next) := by
  intro owners environment before held result reached
  simp only [StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨middle, called, continued⟩ := reached
  exact tail middle.1.1.1 middle.1.1.2 middle.1.2 middle.2
    (body owners environment before held middle called) result continued

private theorem safe_map (change : A → B) (work : Component.InitialOpening.BeaconM n source P KemSK A)
    (body : Safe work) : Safe (change <$> work) := by
  intro owners environment before held result reached
  simp only [StateT.run_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact body owners environment before held actual called

private theorem phase_safe (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase) :
    Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (Component.BeaconFinish.phaseBase index phase) := by
  intro owners environment before held result reached
  simp only [Component.BeaconFinish.phaseBase, StateT.run, support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact held

private theorem rejected_safe (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A) :
    Safe (n := n) (P := P) (KemSK := KemSK) (Component.BeaconFinish.rejectedBase owner reply) := by
  intro owners environment before held result reached
  simp only [Component.BeaconFinish.rejectedBase, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.advance_owner owner.worldOwner .aborted before.2 held actual called

private theorem install_safe (owner : Nat) (shell : BeaconShell) (kernel : Kernel) :
    Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (Component.BeaconFinish.beaconInstallBase owner shell kernel) := by
  intro owners environment before held result reached
  simp only [Component.BeaconFinish.beaconInstallBase, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.beacon_install owner shell kernel before.2 held actual called

private theorem authentication_program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec A) :
    Safe (n := n) (source := source) (P := P) (simulateQ (Component.BeaconFinish.authentication setup) work) := by
  intro owners environment before held result reached
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      have actual := RegistrationNativePlatformPublicAdapterLiveFsIdealFloorOpening.authentication_floor
        setup query owners environment before held middle called
      exact ih middle.1.1.1 middle.1.1.2 middle.1.2 middle.2 actual result continued

private theorem prepare_auth_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    Safe (n := n) (source := source) (P := P) (Component.BeaconFinish.prepareAuthentication setup index pending aborted packet) := by
  apply safe_bind _ _ (phase_safe index (.aborted aborted))
  intro _
  exact authentication_program setup _

private theorem restored_safe (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A) :
    Safe (n := n) (P := P) (KemSK := KemSK) (Component.BeaconFinish.restoredBase index owner reply) := by
  intro owners environment before held result reached
  rw [Component.BeaconFinish.restored_base_run, support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact held

private theorem choice_safe (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    Safe (n := n) (P := P) (KemSK := KemSK) (Component.BeaconFinish.prepareChoice index owner oneTime reply) := by
  cases reply with
  | fail error => exact safe_map _ _ (rejected_safe owner _)
  | div => exact safe_map _ _ (rejected_safe owner _)
  | ok outcome =>
      cases outcome with
      | Err previous => cases previous with
        | Rejected _ => exact safe_map _ _ (restored_safe index owner _)
        | Aborted _ => exact safe_map _ _ (rejected_safe owner _)
      | Ok authenticated => exact safe_pure _

private theorem active_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    Safe (n := n) (P := P) (Component.BeaconFinish.prepareActive setup index owner oneTime pending aborted packet) := by
  apply safe_bind _ _ (prepare_auth_safe setup index pending aborted packet)
  intro reply
  exact choice_safe index owner oneTime reply

private theorem prepared_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    Safe (n := n) (source := source) (P := P) (Component.BeaconFinish.prepare setup index packet) := by
  apply safe_bind _ _ safe_get
  intro owners
  cases selected : owners[index]? with
  | none => exact safe_pure _
  | some owner =>
      cases phase : owner.phase <;> simp only [phase]
      all_goals first
      | exact safe_pure _
      | rename_i pending oneTime
        cases aborted : pending.aborted_state with
        | fail error => exact safe_pure _
        | div => exact safe_pure _
        | ok value => exact active_safe setup index owner oneTime pending value packet

private theorem suffix_safe (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (copied : alloc.vec.Vec U8) (installed : Bool) :
    Safe (n := n) (P := P) (KemSK := KemSK) (Component.BeaconFinish.installSuffix index owner completed copied installed) := by
  cases installed with
  | false => exact rejected_safe owner _
  | true => exact safe_map _ _ (phase_safe index _)

private theorem install_cont_safe (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) :
    Safe (n := n) (P := P) (KemSK := KemSK) (Component.BeaconFinish.installContinuation index owner completed) := by
  unfold Component.BeaconFinish.installContinuation
  cases copiedOutcome : CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | fail error => exact safe_pure _
  | div => exact safe_pure _
  | ok copied =>
      apply safe_bind _ _ (install_safe owner.worldOwner _ completed.kernel)
      intro installed
      exact suffix_safe index owner completed copied installed

private theorem after_opening_safe (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (opened : RustM (core.result.Result (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted)) :
    Safe (n := n) (P := P) (KemSK := KemSK) (Component.BeaconFinish.afterOpening index owner opened) := by
  cases opened with
  | fail error => exact rejected_safe owner _
  | div => exact rejected_safe owner _
  | ok outcome =>
      cases outcome with
      | Err aborted => exact rejected_safe owner _
      | Ok completed => exact install_cont_safe index owner completed

private theorem post_safe (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) :
    Safe (n := n) (P := P) (KemSK := KemSK) (Component.BeaconFinish.post kdf index owner ready) := by
  cases ready with
  | fail error => exact rejected_safe owner _
  | div => exact rejected_safe owner _
  | ok optional =>
      cases optional with
      | none => exact rejected_safe owner _
      | some value =>
          apply safe_bind _ _ (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorOpening.initial_floor kdf value)
          intro opened
          exact after_opening_safe index owner opened

/-- Actual Finish preparation supplies every phase/authentication/refusal floor internally. -/
theorem prepare_floor (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : ServerFloorH before.2.1.1)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.prepare setup index packet).run owners).run environment).run before)) :
    ServerFloorH result.2.2.1.1 := by
  exact prepared_safe setup index packet owners environment before held result reached

/-- Actual Finish post-processing retains every opening/copy/install result and supplies all reached floor facts internally. -/
theorem post_floor (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : ServerFloorH before.2.1.1)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.post kdf index owner ready).run owners).run environment).run before)) :
    ServerFloorH result.2.2.1.1 := by
  exact post_safe kdf index owner ready owners environment before held result reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinishControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinishControl.prepare_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinishControl.prepare_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinishControl.prepare_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorOpening.authentication_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinishControl.post_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinishControl.post_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinishControl.post_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorOpening.initial_floor]
