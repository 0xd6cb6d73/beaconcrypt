-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceInitialCompletionAllowance

/-! The actual Server birth schedule retains its same reference, born kernel/material and physical tables. Its first-record and installed sender share one directional root credit. Total selected-root birth uniqueness remains an internal controller/lifetime obligation. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending (Pending)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}
variable (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
variable (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- The selected Server root spends its initial seal credit exactly at S2B position zero. -/
def serverBirthSealCharge (direction : Direction) (ordinal : Nat) : CellService.Handle → Nat
  | .root => if direction = .serverToBeacon ∧ ordinal = 0 then 1 else 0
  | _ => 0

private theorem build_birth_bind_apply {X Y S : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let actual ← work before; next actual.1 actual.2) := rfl

private theorem build_birth_schedule_run (request : InitialSpec.Domain) (before : State n source P KemSK) :
    ((serverSchedule kdf request).run before) =
      (fun born => ((match born with | none => .div | some value => initialPending request.2 value),
        recordKindState .ratchetKdf true (recordKindState .initialKdf false before))) <$>
      simulateQ cellQueries (prepareBirth kdf false (before.1.1.roots request.1)) := by
  simp only [serverSchedule, recordKind, referenceHandle, StateT.run, build_birth_bind_apply,
    pure_bind, StateT.lift]
  simp only [← bind_pure_comp, bind_assoc, pure_bind]
  apply bind_congr
  intro born
  cases born <;> rfl

private theorem build_birth_schedule_compiled_run (request : InitialSpec.Domain)
    (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((serverSchedule kdf request).run before))).run counter) =
      (fun actual => (((match actual.1 with | none => .div | some value => initialPending request.2 value),
        recordKindState .ratchetKdf true (recordKindState .initialKdf false before)), actual.2)) <$>
      ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
        (simulateQ cellQueries (prepareBirth kdf false (before.1.1.roots request.1))))).run counter) := by
  rw [build_birth_schedule_run]
  simp only [simulateQ_map, StateT.run_map]

private theorem initial_pending_same_born (initial : RegistrationBoundKeySchedule.PublicInitial)
    (born : RustM Kernel × Slot) (pending : Pending Kernel)
    (success : initialPending initial born = .ok (.Ok pending)) :
    born.1 = .ok pending.kernel ∧ born.2 = pending.material := by
  unfold initialPending at success
  generalize original : RegistrationSeedErasure.selected _ _ _ = outcome at success
  cases outcome with
  | fail error => cases success
  | div => cases success
  | ok outcome => cases outcome with
    | Err previous => cases success
    | Ok value =>
      rcases born with ⟨kernel, material⟩
      cases kernel with
      | fail error => cases success
      | div => cases success
      | ok actual => cases success; exact ⟨rfl, rfl⟩

/-- The complete actual birth schedule adds no selected seal, retaining its original markers and first-chain work. -/
theorem compiled_server_schedule_selected_seal_zero (request : InitialSpec.Domain)
    (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((serverSchedule kdf request).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  apply compiled_service_selected_class_bound kdf world stop direction ordinal _ 0 _ counter
  rw [build_birth_schedule_run]
  simp only [isQueryBoundP_map_iff]
  exact RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cells_service_bound .seal _

/-- Every actual scheduled result retains BOTH physical tables through its two real marker updates. -/
theorem compiled_server_schedule_physical_frame (request : InitialSpec.Domain)
    (before : State n source P KemSK) (counter : Nat)
    (result : (InitialSpec.Range request × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((serverSchedule kdf request).run before))).run counter)) :
    physicalTables result.1.2 = physicalTables before := by
  rw [build_birth_schedule_compiled_run] at supported
  simp only [support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  rfl

/-- Actual successful schedule output recovers the SAME evaluated birth kernel/material at its literal entering reference handle. -/
theorem compiled_server_schedule_birth_origin (request : InitialSpec.Domain)
    (before : State n source P KemSK) (counter : Nat)
    (result : (InitialSpec.Range request × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((serverSchedule kdf request).run before))).run counter))
    (pending : Pending Kernel) (success : result.1.1 = .ok (.Ok pending)) :
    some (.ok pending.kernel, pending.material) ∈ support (simulateQ (evaluateCells kdf world stop direction ordinal)
      (simulateQ cellQueries (prepareBirth kdf false (before.1.1.roots request.1)))) := by
  rw [build_birth_schedule_compiled_run] at supported
  simp only [support_map] at supported
  obtain ⟨⟨born, next⟩, queried, rfl⟩ := supported
  have original := compiled_forward_support _ counter (born, next) queried
  cases born with
  | none => cases success
  | some born =>
    have same := initial_pending_same_born request.2 born pending success
    have bornSame : born = (.ok pending.kernel, pending.material) := Prod.ext same.1 same.2
    simpa only [bornSame] using original

/-- The actual evaluated Server birth identifies its exact initial charge without any supplied material-origin certificate. -/
theorem evaluated_server_birth_charge (rootHandle : CellService.Handle) (kernel : Kernel) (material : Slot)
    (supported : some (.ok kernel, material) ∈ support (simulateQ (evaluateCells kdf world stop direction ordinal)
      (simulateQ cellQueries (prepareBirth kdf false rootHandle)))) :
    birthInitialCharge false material = serverBirthSealCharge direction ordinal rootHandle := by
  cases rootHandle with
  | root =>
    rw [evaluated_birth_root_run] at supported
    simp only [support_pure, Set.mem_singleton_iff] at supported
    have same : material = slotAt kdf world direction ordinal .serverToBeacon 0 :=
      congrArg Prod.snd (Option.some.inj supported)
    rw [same]
    cases direction <;> cases ordinal <;>
      simp [serverBirthSealCharge, birthInitialCharge, slotAt, RegistrationNativePlatformPublicAdapterLiveFsCtxCell.slotAt]
  | lineage lineage index =>
    have original := evaluated_birth_full_support kdf world stop direction ordinal false (.lineage lineage index) _ supported
    rw [birth_lineage_run] at original
    simp only [support_pure, Set.mem_singleton_iff] at original
    cases original
  | known chain =>
    have original := evaluated_birth_full_support kdf world stop direction ordinal false (.known chain) _ supported
    rcases birth_nonroot_material kdf false (.known chain) (by intro impossible; cases impossible)
        (some (.ok kernel, material)) original with impossible | ⟨born, actual, same⟩
    · cases impossible
    · have materialSame : material = .known actual := congrArg Prod.snd (Option.some.inj same)
      rw [materialSame]
      rfl

/-- The selected Server birth divides one role credit between its exact initial seal and SAME kernel sender. -/
theorem evaluated_server_birth_sender (rootHandle : CellService.Handle) (kernel : Kernel) (material : Slot)
    (supported : some (.ok kernel, material) ∈ support (simulateQ (evaluateCells kdf world stop direction ordinal)
      (simulateQ cellQueries (prepareBirth kdf false rootHandle)))) :
    sendPotential direction ordinal kernel.send_chain =
      birthRoleCredit direction false rootHandle - serverBirthSealCharge direction ordinal rootHandle := by
  have paid := evaluated_birth_role_allowance kdf world stop direction ordinal false rootHandle kernel material supported
  rw [evaluated_server_birth_charge kdf world stop direction ordinal rootHandle kernel material supported] at paid
  omega

/-- The initial selected charge is part of the one Server-direction root role credit. -/
theorem server_birth_charge_le_role (rootHandle : CellService.Handle) :
    serverBirthSealCharge direction ordinal rootHandle ≤ birthRoleCredit direction false rootHandle := by
  cases rootHandle with
  | root => cases direction <;> cases ordinal <;> simp [serverBirthSealCharge, birthRoleCredit]
  | lineage lineage index => exact Nat.le_refl _
  | known chain => exact Nat.le_refl _

/-- The entire actual Build service spends only the initial part of its SAME entering root-reference credit. -/
theorem compiled_build_service_birth_bound (decode : AdaptiveCtxReceive.RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Build.service kdf decode allocation recordWriter credential writer control reference initial).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true)
        (serverBirthSealCharge direction ordinal (before.1.1.roots reference)) := by
  unfold Build.service
  simp only [StateT.run_bind, simulateQ_bind]
  rw [← Nat.zero_add (serverBirthSealCharge direction ordinal (before.1.1.roots reference))]
  refine isQueryBoundP_bind (n := 0) (m := serverBirthSealCharge direction ordinal (before.1.1.roots reference))
    (compiled_server_schedule_selected_seal_zero kdf world stop direction ordinal (reference, initial) before counter) ?_
  intro actual supported
  rcases actual with ⟨⟨outcome, reached⟩, next⟩
  cases outcome with
  | fail error => exact isQueryBoundP_pure _ _ _
  | div => exact isQueryBoundP_pure _ _ _
  | ok outcome => cases outcome with
    | Err previous => exact isQueryBoundP_pure _ _ _
    | Ok pending =>
      have born := compiled_server_schedule_birth_origin kdf world stop direction ordinal (reference, initial)
        before counter ((.ok (.Ok pending), reached), next) supported pending rfl
      have charge := evaluated_server_birth_charge kdf world stop direction ordinal
        (before.1.1.roots reference) pending.kernel pending.material born
      have bounded := compiled_from_initial_selected_seal_bound kdf world stop direction ordinal decode allocation
        recordWriter credential writer control pending reached next
      rw [charge] at bounded
      exact bounded

/-- The SAME actual Build service result installs only the remaining sender part of that one entering root credit. -/
theorem compiled_build_service_sender_allowance (decode : AdaptiveCtxReceive.RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : State n source P KemSK) (counter : Nat)
    (result : (Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Build.service kdf decode allocation recordWriter credential writer control reference initial).run before))).run counter)) :
    recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world +
        (birthRoleCredit direction false (before.1.1.roots reference) -
          serverBirthSealCharge direction ordinal (before.1.1.roots reference)) := by
  simp only [Build.service, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨⟨outcome, reached⟩, next⟩, queried, continued⟩ := supported
  have frame := compiled_server_schedule_physical_frame kdf world stop direction ordinal (reference, initial)
    before counter ((outcome, reached), next) queried
  have allowance := record_allowance_frame direction ordinal before.1.1.server.world.world reached.1.1.server.world.world
    (congrArg Prod.fst frame) (congrArg Prod.snd frame)
  cases outcome with
  | fail error =>
    change result ∈ support (pure ((some (.fail error), reached), next)) at continued
    simp only [support_pure, Set.mem_singleton_iff] at continued
    subst result
    change recordAllowance direction ordinal reached.1.1.server.world.world ≤ _
    rw [allowance]
    exact Nat.le_add_right _ _
  | div =>
    change result ∈ support (pure ((some .div, reached), next)) at continued
    simp only [support_pure, Set.mem_singleton_iff] at continued
    subst result
    change recordAllowance direction ordinal reached.1.1.server.world.world ≤ _
    rw [allowance]
    exact Nat.le_add_right _ _
  | ok outcome => cases outcome with
    | Err previous =>
      change result ∈ support (pure ((some (.ok (.Err previous)), reached), next)) at continued
      simp only [support_pure, Set.mem_singleton_iff] at continued
      subst result
      change recordAllowance direction ordinal reached.1.1.server.world.world ≤ _
      rw [allowance]
      exact Nat.le_add_right _ _
    | Ok pending =>
      have born := compiled_server_schedule_birth_origin kdf world stop direction ordinal (reference, initial)
        before counter ((.ok (.Ok pending), reached), next) queried pending rfl
      have sender := evaluated_server_birth_sender kdf world stop direction ordinal
        (before.1.1.roots reference) pending.kernel pending.material born
      have paid := compiled_from_initial_allowance kdf world stop direction ordinal decode allocation recordWriter
        credential writer control pending reached next result continued
      rw [allowance, sender] at paid
      exact paid

/-- Initial selected charge plus SAME reached physical allowance share one entering root-direction credit for the complete service. -/
theorem compiled_build_service_birth_payment (decode : AdaptiveCtxReceive.RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : State n source P KemSK) (counter : Nat)
    (result : (Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Build.service kdf decode allocation recordWriter credential writer control reference initial).run before))).run counter)) :
    serverBirthSealCharge direction ordinal (before.1.1.roots reference) +
      recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world + birthRoleCredit direction false (before.1.1.roots reference) := by
  have paid := compiled_build_service_sender_allowance kdf world stop direction ordinal decode allocation recordWriter
    credential writer control reference initial before counter result supported
  have split := server_birth_charge_le_role direction ordinal (before.1.1.roots reference)
  omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverBirthSealCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverBirthSealCharge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_schedule_selected_seal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_schedule_selected_seal_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_schedule_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_schedule_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_schedule_birth_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_schedule_birth_origin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_server_birth_charge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_server_birth_charge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_server_birth_sender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_server_birth_sender

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_charge_le_role' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_charge_le_role

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_service_birth_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_service_birth_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_service_sender_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_service_sender_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_service_birth_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_service_birth_payment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverBirthSealCharge excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_schedule_selected_seal_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cells_service_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_schedule_physical_frame excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_schedule_birth_origin includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_forward_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_server_birth_charge includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_root_run, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_nonroot_material]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_server_birth_sender includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_role_allowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_charge_le_role excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_service_birth_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_from_initial_selected_seal_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_schedule_birth_origin]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_service_sender_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_from_initial_allowance, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_server_birth_sender]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_service_birth_payment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_service_sender_allowance]
