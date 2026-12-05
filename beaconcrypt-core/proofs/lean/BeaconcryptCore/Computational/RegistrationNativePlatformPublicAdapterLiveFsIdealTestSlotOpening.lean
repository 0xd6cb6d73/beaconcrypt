-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation

/-! The original first-opening completion carries its exact published kernel through every public plaintext and binding gate. The selected root's sending chain is recovered structurally before material interpretation, and original failure branches remain present. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening
open RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion (Completed afterOpen outcome)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore (KernelAt)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation (RootKernel)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K Plaintext : Type}

/-- Every successful original completion retains the supplied opaque kernel, independently of its plaintext gates. -/
theorem after_open_kernel (agreement : agreement.BeaconAgreement) (rejected : pqxdh.BeaconAborted)
    (entry : K) (opened : core.option.Option (record.OpenedRecord (Slice U8))) (result : Completed K)
    (returned : afterOpen agreement rejected entry opened = ok (.Ok result)) : result.kernel = entry := by
  have fixed := after_open_map (fun _ : K => entry) agreement rejected entry opened
  rw [returned] at fixed
  change (ok (core.result.Result.Ok result) : RustM (core.result.Result (Completed K) pqxdh.BeaconAborted)) =
    ok (core.result.Result.Ok (mapCompleted (fun _ : K => entry) result)) at fixed
  exact congrArg Completed.kernel (core.result.Result.Ok.inj (RustM.ok.inj fixed))

/-- The actual optional wrapper has the exact first-opening rollback/publication equation at the original carrier. -/
theorem first_finish (send receive next : ChainH) (material : Slot) (context : record.OpenFrameContext)
    (reply : core.option.Option Plaintext) :
    finish (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) reply =
      match reply with
      | .None => ok (PqxdhServerAuthBeaconFirstOpening.initial send receive, .None)
      | .Some plaintext => ok (PqxdhServerAuthBeaconFirstOpening.published send next,
          .Some ⟨plaintext, context.sender_kid, 1#u64⟩) := by
  cases reply with
  | none => rfl
  | some plaintext =>
      simp only [finish, (first_opening_getters send receive next material context).1, bind_tc_ok]
      rw [RawCtxChainReceive.normalFinish_exact, PqxdhServerAuthBeaconFirstOpening.finish_one]
      rfl

private theorem rust_bind {A B : Type} (work : RustM A) (next : A → RustM B) (result : B)
    (returned : (do let value ← work; next value) = ok result) :
    ∃ value, work = ok value ∧ next value = ok result := by
  cases work with
  | fail error => cases returned
  | div => cases returned
  | ok value => exact ⟨value, rfl, returned⟩

/-- Every successful first completion retains the supplied send chain and original zero send counter. -/
theorem completed_sender (agreement : agreement.BeaconAgreement) (send receive next : ChainH)
    (material : Slot) (context : record.OpenFrameContext) (reply : core.option.Option (Slice U8))
    (result : Completed Kernel)
    (returned : completed agreement (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) reply = ok (.Ok result)) :
    result.kernel.send_chain = send ∧ result.kernel.control.send_sequence.val = 0 := by
  unfold completed at returned
  obtain ⟨keyId, _key, continued⟩ := rust_bind _ _ _ returned
  obtain ⟨rejected, _reject, later⟩ := rust_bind _ _ _ continued
  rw [first_finish] at later
  cases reply with
  | none =>
      simp only [bind_tc_ok] at later
      have fields := after_open_kernel agreement rejected (PqxdhServerAuthBeaconFirstOpening.initial send receive)
        .None result later
      rw [fields]
      exact ⟨rfl, rfl⟩
  | some plaintext =>
      simp only [bind_tc_ok] at later
      have fields := after_open_kernel agreement rejected (PqxdhServerAuthBeaconFirstOpening.published send next)
        (.Some ⟨plaintext, context.sender_kid, 1#u64⟩) result later
      rw [fields]
      exact ⟨rfl, rfl⟩

/-- The selected root's complementary first send chain remains aligned in every successful Beacon completion. -/
theorem completed_at (agreement : agreement.BeaconAgreement) (receive next : ChainH)
    (material : Slot) (context : record.OpenFrameContext) (reply : core.option.Option (Slice U8))
    (result : Completed Kernel)
    (returned : completed agreement
      (PqxdhServerAuthBeaconFirstOpening.opening (.beaconToServer, .lineage 0) receive next material context) reply = ok (.Ok result)) :
    KernelAt .beaconToServer result.kernel := by
  have fields := completed_sender agreement (.beaconToServer, .lineage 0) receive next material context reply result returned
  unfold KernelAt
  rw [fields.1, fields.2]


/-- Actual payload completion retains selected-root send alignment on the same returned response and reached Word. -/
theorem suffix_at (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (receive next : ChainH) (material : Slot) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ∀ result ∈ support ((((payloadSuffix ready (.beaconToServer, .lineage 0) receive next material context).run owners).run environment).run before),
      ∀ response : Completed Kernel, result.1.1.1 = ok (.Ok response) → KernelAt .beaconToServer response.kernel := by
  intro result reached response returned
  simp only [payloadSuffix, StateT.run, support_map] at reached
  obtain ⟨actual, _called, rfl⟩ := reached
  exact completed_at (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready)
    receive next material context actual.1 response returned

/-- The actual selected reference root supplies the complementary sending lineage in every successful first opening. -/
theorem cell_at (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ∀ result ∈ support ((((cellOpening kdf ready context).run owners).run environment).run before),
      ∀ response : Completed Kernel, result.1.1.1 = ok (.Ok response) →
        RootKernel (before.2.1.1.roots ready.reference) .beaconToServer response.kernel := by
  intro result reached response returned selectedRoot
  have chains : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf
      (before.2.1.1.roots ready.reference) = some ((.serverToBeacon, .lineage 0), (.beaconToServer, .lineage 0)) := by
    rw [selectedRoot]
    rfl
  simp only [cellOpening, StateT.run, chains, mem_support_bind_iff] at reached
  obtain ⟨derived, _called, continued⟩ := reached
  exact suffix_at ready (.serverToBeacon, .lineage 0) derived.1 derived.2 context owners environment before
    result continued response returned


private theorem rejected_no_completion (agreement : agreement.BeaconAgreement) (response : Completed K)
    (returned : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.rejected agreement = ok (.Ok response)) : False := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.rejected at returned
  obtain ⟨aborted, _rejected, rest⟩ := rust_bind _ _ _ returned
  cases rest

/-- The complete original initial parser supplies the root/kernel link internally and retains every malformed/refused outcome. -/
theorem initial_at (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ∀ result ∈ support ((((initialOpening kdf ready).run owners).run environment).run before),
      ∀ response : Completed Kernel, result.1.1.1 = ok (.Ok response) →
        RootKernel (before.2.1.1.roots ready.reference) .beaconToServer response.kernel := by
  intro result reached response returned
  cases parsed : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
    ready.candidate.server_binding.identity_key_id with
  | fail error =>
      simp only [initialOpening, StateT.run, parsed, support_pure, Set.mem_singleton_iff] at reached
      subst result
      cases returned
  | div =>
      simp only [initialOpening, StateT.run, parsed, support_pure, Set.mem_singleton_iff] at reached
      subst result
      cases returned
  | ok selected =>
      cases selected with
      | none =>
          simp only [initialOpening, StateT.run, parsed, support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact False.elim (rejected_no_completion _ _ returned)
      | some context =>
          simp only [initialOpening, StateT.run, parsed] at reached
          exact cell_at kdf ready context owners
            (markEnv (markEnv environment [.initialKdf]) [.ratchetKdf]) before result reached response returned


open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects (SameKernels)

private theorem payload_word_same (material : Slot) (prepared : U64) (payload : Slice U8) (context : record.OpenFrameContext)
    (before : State n source P KemSK) (result : Option Pqxdh.Bytes × State n source P KemSK)
    (reached : result ∈ support ((payloadWord material prepared payload context).run before)) :
    SameKernels result.2.1.1 before.1.1 := by
  rw [payloadWord, world_work_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  simp only [payloadWorld, StateT.run, mem_support_bind_iff] at called
  obtain ⟨reply, _queried, returned⟩ := called
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst actual
  cases RawCtxFrameDecoding.fromPayload (TranscriptAuthParts.absSlice payload)
  all_goals
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    intro owner
    cases owner <;> rfl

/-- The actual ABI and current-only mask retain every native kernel, route and root handle after the same payload result. -/
theorem payload_native (material : Slot) (prepared : U64) (payload : Slice U8) (context : record.OpenFrameContext)
    (before : State n source P KemSK) (result : core.option.Option (Slice U8) × State n source P KemSK)
    (reached : result ∈ support ((payloadMaskedWord material prepared payload context).run before)) :
    SameKernels result.2.1.1 before.1.1 := by
  simp only [payloadMaskedWord, Component.finishNative, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  change actual ∈ support ((payloadAbiWord material prepared payload context).run before) at called
  simp only [payloadAbiWord, StateT.run_map, support_map] at called
  obtain ⟨opened, entered, rfl⟩ := called
  exact payload_word_same material prepared payload context before opened entered


private theorem suffix_stable (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (send receive next : ChainH) (material : Slot) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ∀ result ∈ support ((((payloadSuffix ready send receive next material context).run owners).run environment).run before),
      SameKernels result.2.2.1.1 before.2.1.1 ∧ result.2.1 = before.1 ∧ result.1.1.2 = owners := by
  intro result reached
  simp only [payloadSuffix, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact ⟨payload_native material 1#u64 ready.applicationCiphertext context before.2 actual called, rfl, rfl⟩

private theorem cell_stable (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ∀ result ∈ support ((((cellOpening kdf ready context).run owners).run environment).run before),
      SameKernels result.2.2.1.1 before.2.1.1 ∧ result.2.1 = before.1 ∧ result.1.1.2 = owners := by
  intro result reached
  cases selected : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf (before.2.1.1.roots ready.reference) with
  | none =>
      simp only [cellOpening, StateT.run, selected, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨⟨rfl, (fun _ => rfl), rfl, rfl, rfl⟩, rfl, rfl⟩
  | some chains =>
      simp only [cellOpening, StateT.run, selected, mem_support_bind_iff] at reached
      obtain ⟨derived, _called, continued⟩ := reached
      exact suffix_stable ready chains.2 chains.1 derived.1 derived.2 context owners environment before result continued

/-- The entire initial opening retains original observations, detached owners and native kernel storage on every outcome. -/
theorem initial_stable (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ∀ result ∈ support ((((initialOpening kdf ready).run owners).run environment).run before),
      SameKernels result.2.2.1.1 before.2.1.1 ∧ result.2.1 = before.1 ∧ result.1.1.2 = owners := by
  intro result reached
  cases parsed : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
    ready.candidate.server_binding.identity_key_id with
  | fail error =>
      simp only [initialOpening, StateT.run, parsed, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨⟨rfl, (fun _ => rfl), rfl, rfl, rfl⟩, rfl, rfl⟩
  | div =>
      simp only [initialOpening, StateT.run, parsed, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨⟨rfl, (fun _ => rfl), rfl, rfl, rfl⟩, rfl, rfl⟩
  | ok selected =>
      cases selected with
      | none =>
          simp only [initialOpening, StateT.run, parsed, support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact ⟨⟨rfl, (fun _ => rfl), rfl, rfl, rfl⟩, rfl, rfl⟩
      | some context =>
          simp only [initialOpening, StateT.run, parsed] at reached
          exact cell_stable kdf ready context owners
            (markEnv (markEnv environment [.initialKdf]) [.ratchetKdf]) before result reached

/-- One actual supported initial-opening result supplies both stable storage and its successful selected-root kernel internally. -/
theorem initial_fields (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ∀ result ∈ support ((((initialOpening kdf ready).run owners).run environment).run before),
      (SameKernels result.2.2.1.1 before.2.1.1 ∧ result.2.1 = before.1 ∧ result.1.1.2 = owners) ∧
      ∀ response : Completed Kernel, result.1.1.1 = ok (.Ok response) →
        RootKernel (before.2.1.1.roots ready.reference) .beaconToServer response.kernel := by
  intro result reached
  exact ⟨initial_stable kdf ready owners environment before result reached,
    initial_at kdf ready owners environment before result reached⟩


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.after_open_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.after_open_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.first_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.first_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.completed_sender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.completed_sender

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.completed_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.completed_at

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.suffix_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.suffix_at

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.cell_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.cell_at

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.initial_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.initial_at

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.payload_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.payload_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.initial_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.initial_stable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.initial_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.initial_fields

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.after_open_kernel includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_open_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.first_finish includes [
  BeaconcryptCore.Computational.PqxdhServerAuthBeaconFirstOpening.finish_one,
  BeaconcryptCore.Computational.RawCtxChainReceive.normalFinish_exact]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.completed_sender includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.after_open_kernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.first_finish]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.suffix_at includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.completed_at]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.initial_at includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.cell_at]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.initial_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.initial_at,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotOpening.initial_stable]
