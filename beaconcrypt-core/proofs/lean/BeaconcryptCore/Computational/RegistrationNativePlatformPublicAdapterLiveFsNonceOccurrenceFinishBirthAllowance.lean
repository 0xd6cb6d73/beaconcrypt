-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceBuildBirthAllowance
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsFinish

/-! Whole actual Finish makes no selected seal. Its first-opening completion retains the original independent sender, and actual payload callbacks retain both physical tables through the reached current mask. Birth/install payment and total selected-owner lifetime remain internal downstream joins. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion (Completed)
open RawCtxSelectedMessageKey (Slot)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}
variable (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
variable (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- The actual observed Finish has zero selected seals at every entering observation list and full Word. -/
theorem compiled_finish_observed_selected_seal_zero (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.BeaconFinish.observed setup selected pairs publicKey challenge exposed rootIndex index packet).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 :=
  compiled_service_selected_class_bound kdf world stop direction ordinal _ 0
    (RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_observed_class setup selected pairs publicKey challenge exposed
      .seal rootIndex index packet before) counter

/-- The whole actual Finish returns its real observations and full reached state with zero selected seals. -/
theorem compiled_finish_selected_seal_zero (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 :=
  compiled_service_selected_class_bound kdf world stop direction ordinal _ 0
    (RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_class setup selected pairs publicKey challenge exposed
      .seal rootIndex index packet before) counter

private theorem finish_birth_map_apply {X Y S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = (fun actual => (f actual.1, actual.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

private theorem finish_rust_bind_success {X Y : Type} (action : RustM X) (next : X → RustM Y)
    (result : Y) (success : (do let value ← action; next value) = .ok result) :
    ∃ value, action = .ok value ∧ next value = .ok result := by
  cases action with
  | fail error => cases success
  | div => cases success
  | ok value => exact ⟨value, rfl, success⟩

private theorem after_open_same_kernel (agreement : agreement.BeaconAgreement) (rejected : pqxdh.BeaconAborted)
    (kernel : Kernel) (opened : core.option.Option (record.OpenedRecord (Slice U8)))
    (completed : Completed Kernel)
    (success : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen
      agreement rejected kernel opened = .ok (.Ok completed)) : completed.kernel = kernel := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen at success
  cases opened with
  | none => cases success
  | some opened =>
    obtain ⟨size, _, success⟩ := finish_rust_bind_success _ _ _ success
    split at success
    · cases success
    · obtain ⟨⟨headBytes, application⟩, _, success⟩ := finish_rust_bind_success _ _ _ success
      obtain ⟨converted, _, success⟩ := finish_rust_bind_success _ _ _ success
      cases converted with
      | Err error => cases success
      | Ok converted =>
        obtain ⟨authenticated, _, success⟩ := finish_rust_bind_success _ _ _ success
        cases authenticated with
        | Err error => cases success
        | Ok authenticated =>
          obtain ⟨keyId, _, success⟩ := finish_rust_bind_success _ _ _ success
          obtain ⟨binding, _, success⟩ := finish_rust_bind_success _ _ _ success
          obtain ⟨control, _, success⟩ := finish_rust_bind_success _ _ _ success
          cases success
          rfl

private theorem first_opening_finish_sender (send receive next : ChainH) (material : Slot)
    (context : record.OpenFrameContext) (plaintext : core.option.Option (Slice U8))
    (kernel : Kernel) (opened : core.option.Option (record.OpenedRecord (Slice U8)))
    (success : Component.InitialOpening.finish
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) plaintext = .ok (kernel, opened)) :
    kernel.send_chain = send := by
  cases plaintext with
  | none => cases success; rfl
  | some plaintext =>
    rw [Component.InitialOpening.finish, (Component.InitialOpening.first_opening_getters send receive next material context).1] at success
    simp only [bind_tc_ok] at success
    have actual := RawCtxChainReceive.normalFinish_exact
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context)
      (.Some (⟨plaintext, context.sender_kid, 1#u64⟩ : record.OpenedRecord (Slice U8)))
    have same := congrArg Prod.fst (RustM.ok.inj (actual.symm.trans success))
    dsimp only at same
    rw [← same]
    exact normal_receive_finish_sender _ _

/-- Every successful original first-opening completion keeps the independent supplied sender through all plaintext/authentication checks. -/
theorem first_opening_completed_sender (agreement : agreement.BeaconAgreement)
    (send receive next : ChainH) (material : Slot) (context : record.OpenFrameContext)
    (plaintext : core.option.Option (Slice U8)) (completed : Completed Kernel)
    (success : Component.InitialOpening.completed agreement
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) plaintext = .ok (.Ok completed)) :
    completed.kernel.send_chain = send := by
  unfold Component.InitialOpening.completed at success
  obtain ⟨keyId, _, success⟩ := finish_rust_bind_success _ _ _ success
  obtain ⟨rejected, _, success⟩ := finish_rust_bind_success _ _ _ success
  obtain ⟨⟨kernel, opened⟩, finished, success⟩ := finish_rust_bind_success _ _ _ success
  rw [after_open_same_kernel agreement rejected kernel opened completed success]
  exact first_opening_finish_sender send receive next material context plaintext kernel opened finished

private theorem finish_payload_world_frame (material : Slot) (prepared : U64) (payload : Slice U8)
    (context : record.OpenFrameContext) (before : State n source P KemSK)
    (result : Option Pqxdh.Bytes × State n source P KemSK)
    (supported : result ∈ support ((Component.InitialOpening.payloadWord material prepared payload context).run before)) :
    physicalTables result.2 = physicalTables before := by
  apply physical_world_frame (Component.InitialOpening.payloadWorld material prepared payload context) before _ result supported
  intro actual supported
  simp only [Component.InitialOpening.payloadWorld, StateT.run, mem_support_bind_iff] at supported
  obtain ⟨reply, _, returned⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst actual
  cases parsed : RawCtxFrameDecoding.fromPayload (TranscriptAuthParts.absSlice payload) <;> rfl

/-- The actual compound payload callback retains both physical tables across optional conversion and its reached current-only mask. -/
theorem finish_payload_physical_frame (material : Slot) (prepared : U64) (payload : Slice U8)
    (context : record.OpenFrameContext) (before : State n source P KemSK)
    (result : core.option.Option (Slice U8) × State n source P KemSK)
    (supported : result ∈ support ((Component.InitialOpening.payloadMaskedWord material prepared payload context).run before)) :
    physicalTables result.2 = physicalTables before := by
  simp only [Component.InitialOpening.payloadMaskedWord, Component.finishNative, StateT.run, support_map] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  simp only [Component.InitialOpening.payloadAbiWord, finish_birth_map_apply, support_map] at entered
  obtain ⟨opened, queried, rfl⟩ := entered
  exact finish_payload_world_frame material prepared payload context before opened queried

/-- The actual first-opening suffix retains BOTH physical tables and all reached optional-payload effects. -/
theorem finish_payload_suffix_physical_frame
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (send receive next : ChainH) (material : Slot) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (core.result.Result (Completed Kernel) pqxdh.BeaconAborted) ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((Component.InitialOpening.payloadSuffix ready send receive next material context).run owners).run environment).run before)) :
    physicalTables result.2.2 = physicalTables before.2 := by
  simp only [Component.InitialOpening.payloadSuffix, StateT.run, support_map] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  exact finish_payload_physical_frame material 1#u64 ready.applicationCiphertext context before.2 actual entered

/-- The SAME actual successful first-opening suffix carries its independent supplied sender into completion. -/
theorem finish_payload_suffix_sender
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (send receive next : ChainH) (material : Slot) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (core.result.Result (Completed Kernel) pqxdh.BeaconAborted) ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((Component.InitialOpening.payloadSuffix ready send receive next material context).run owners).run environment).run before))
    (completed : Completed Kernel) (success : result.1.1.1 = .ok (.Ok completed)) :
    completed.kernel.send_chain = send := by
  simp only [Component.InitialOpening.payloadSuffix, StateT.run, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  exact first_opening_completed_sender (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready)
    send receive next material context actual.1 completed success

/-- Actual reference lookup and first-chain work retain BOTH physical tables on every refused or completed opening path. -/
theorem finish_cell_opening_physical_frame
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (core.result.Result (Completed Kernel) pqxdh.BeaconAborted) ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((Component.InitialOpening.cellOpening kdf ready context).run owners).run environment).run before)) :
    physicalTables result.2.2 = physicalTables before.2 := by
  simp only [Component.InitialOpening.cellOpening, StateT.run] at supported
  cases found : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf (before.2.1.1.roots ready.reference) with
  | none =>
    simp only [found, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | some chains =>
    rcases chains with ⟨first, second⟩
    simp only [found, mem_support_bind_iff] at supported
    obtain ⟨derived, _, continued⟩ := supported
    exact finish_payload_suffix_physical_frame ready second first derived.1 derived.2 context owners environment before result continued

private theorem initial_second_chain_credit (rootHandle : CellService.Handle) (first second : ChainH)
    (found : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf rootHandle = some (first, second)) :
    sendPotential direction ordinal second = birthRoleCredit direction true rootHandle := by
  cases rootHandle with
  | root =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH] at found
    have same := congrArg Prod.snd (Option.some.inj found)
    dsimp only at same
    rw [← same]
    cases direction <;> simp [sendPotential, birthRoleCredit]
  | lineage lineage index => cases found
  | known chain =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH] at found
    have same := congrArg Prod.snd (Option.some.inj found)
    dsimp only at same
    rw [← same]
    rfl

/-- A successful actual first opening derives its sender credit from the SAME entering stored root reference internally. -/
theorem finish_cell_opening_sender_credit
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (core.result.Result (Completed Kernel) pqxdh.BeaconAborted) ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((Component.InitialOpening.cellOpening kdf ready context).run owners).run environment).run before))
    (completed : Completed Kernel) (success : result.1.1.1 = .ok (.Ok completed)) :
    sendPotential direction ordinal completed.kernel.send_chain = birthRoleCredit direction true (before.2.1.1.roots ready.reference) := by
  simp only [Component.InitialOpening.cellOpening, StateT.run] at supported
  cases found : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf (before.2.1.1.roots ready.reference) with
  | none =>
    simp only [found, support_pure, Set.mem_singleton_iff] at supported
    subst result
    cases success
  | some chains =>
    rcases chains with ⟨first, second⟩
    simp only [found, mem_support_bind_iff] at supported
    obtain ⟨derived, _, continued⟩ := supported
    have sender := finish_payload_suffix_sender ready second first derived.1 derived.2 context owners environment before result continued completed success
    rw [sender]
    exact initial_second_chain_credit kdf direction ordinal (before.2.1.1.roots ready.reference) first second found

/-- Every actual initial parser/KDF/opening branch retains BOTH physical tables, including all pre-opening failures. -/
theorem finish_initial_opening_physical_frame
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (core.result.Result (Completed Kernel) pqxdh.BeaconAborted) ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((Component.InitialOpening.initialOpening kdf ready).run owners).run environment).run before)) :
    physicalTables result.2.2 = physicalTables before.2 := by
  simp only [Component.InitialOpening.initialOpening, StateT.run] at supported
  cases parsed : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
    ready.candidate.server_binding.identity_key_id with
  | fail error =>
    simp only [parsed, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | div =>
    simp only [parsed, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | ok admittedContext => cases admittedContext with
    | none =>
      simp only [parsed, support_pure, Set.mem_singleton_iff] at supported
      subst result
      rfl
    | some context =>
      simp only [parsed] at supported
      exact finish_cell_opening_physical_frame kdf ready context owners _ before result supported

/-- Every actual successful initial opening derives its SAME kernel's directional sender credit from its entering reference. -/
theorem finish_initial_opening_sender_credit
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (core.result.Result (Completed Kernel) pqxdh.BeaconAborted) ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((Component.InitialOpening.initialOpening kdf ready).run owners).run environment).run before))
    (completed : Completed Kernel) (success : result.1.1.1 = .ok (.Ok completed)) :
    sendPotential direction ordinal completed.kernel.send_chain = birthRoleCredit direction true (before.2.1.1.roots ready.reference) := by
  simp only [Component.InitialOpening.initialOpening, StateT.run] at supported
  cases parsed : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
    ready.candidate.server_binding.identity_key_id with
  | fail error =>
    simp only [parsed, support_pure, Set.mem_singleton_iff] at supported
    subst result
    cases success
  | div =>
    simp only [parsed, support_pure, Set.mem_singleton_iff] at supported
    subst result
    cases success
  | ok admittedContext => cases admittedContext with
    | none =>
      simp only [parsed, support_pure, Set.mem_singleton_iff] at supported
      subst result
      unfold RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.rejected at success
      obtain ⟨aborted, _, success⟩ := finish_rust_bind_success _ _ _ success
      cases success
    | some context =>
      simp only [parsed] at supported
      exact finish_cell_opening_sender_credit kdf direction ordinal ready context owners _ before result supported completed success

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_observed_selected_seal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_observed_selected_seal_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_selected_seal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_selected_seal_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.first_opening_completed_sender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.first_opening_completed_sender

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_payload_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_payload_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_payload_suffix_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_payload_suffix_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_payload_suffix_sender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_payload_suffix_sender

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_cell_opening_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_cell_opening_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_cell_opening_sender_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_cell_opening_sender_credit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_initial_opening_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_initial_opening_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_initial_opening_sender_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_initial_opening_sender_credit

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_observed_selected_seal_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_observed_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_selected_seal_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.first_opening_completed_sender includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_receive_finish_sender]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_payload_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_world_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_payload_suffix_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_payload_physical_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_payload_suffix_sender includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.first_opening_completed_sender]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_cell_opening_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_payload_suffix_physical_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_cell_opening_sender_credit includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_payload_suffix_sender]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_initial_opening_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_cell_opening_physical_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_initial_opening_sender_credit includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_cell_opening_sender_credit]
