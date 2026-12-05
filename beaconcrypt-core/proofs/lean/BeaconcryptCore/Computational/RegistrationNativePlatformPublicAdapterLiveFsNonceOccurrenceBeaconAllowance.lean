-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceOwnerReceiveAllowance

/-! Physical Beacon record storage pays its actual selected query charge from the same reached kernel and retains all lower physical tables before publication. Inactive phases, raw attempts, optional replies and full Frame/Word/counter state stay intact. Concrete same-current publication pays aggregate physical allowance; global startup and root-birth/lifetime allowance remain downstream internal work. -/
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
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon (Phase)
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

private def stored_beacon_owner (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : Kernel) (attempts : Nat) :
    Component.Records.RecordOwner Unit :=
  ⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, (), attempts⟩

/-- The actual phase/shell/kernel and original query determine the stored Beacon charge. -/
noncomputable def beaconQueryCharge (direction : Direction) (ordinal : Nat)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (storage : Component.Records.RecordBeacon) : Nat :=
  match storage.1 with
  | .inactive _ => 0
  | .established shell kernel => ownerQueryCharge direction ordinal shell.identityKeyId query
      (stored_beacon_owner shell kernel storage.2)

private theorem active_beacon_run
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : Kernel) (attempts : Nat)
    (past : Frames) (before : State n source P KemSK) (counter : Nat) :
    (simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((Component.Records.beaconRecords reserve decode query (.established shell kernel, attempts)).run past).run before))).run counter =
    (fun actual => ((((actual.1.1.1.1, (.established shell actual.1.1.1.2.kernel, actual.1.1.1.2.rawAttempts)), actual.1.1.2), actual.1.2), actual.2)) <$>
      (simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((((Component.Records.ownerHandler reserve shell.identityKeyId decode query).run
          (stored_beacon_owner shell kernel attempts)).run past).run before))).run counter := by
  simp only [Component.Records.beaconRecords, RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler,
    bind_pure_comp, simulateQ_map, StateT.run_map]
  rfl

/-- Every actual physical Beacon storage query internally inherits its literal owner charge, or zero when inactive. -/
theorem compiled_beacon_query_bound
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (storage : Component.Records.RecordBeacon) (past : Frames) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((((Component.Records.beaconRecords reserve decode query).run storage).run past).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (beaconQueryCharge direction ordinal query storage) := by
  change ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
    (((Component.Records.beaconRecords reserve decode query storage).run past).run before))).run counter).IsQueryBoundP _ _
  rcases storage with ⟨phase, attempts⟩
  cases phase with
  | inactive phase =>
    cases query <;>
      simp only [Component.Records.beaconRecords, RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler,
        StateT.run_pure, simulateQ_pure, beaconQueryCharge]
    all_goals exact isQueryBoundP_pure _ _ _
  | established shell kernel =>
    rw [active_beacon_run kdf world stop direction ordinal reserve decode query shell kernel attempts past before counter,
      isQueryBoundP_map_iff]
    exact compiled_owner_query_bound kdf world stop direction ordinal reserve shell.identityKeyId decode query
      (stored_beacon_owner shell kernel attempts) past before counter

/-- SAME supported storage result pays charge and returned phase allowance, retaining actual lower physical tables. -/
theorem compiled_beacon_query_paid
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (storage : Component.Records.RecordBeacon) (past : Frames) (before : State n source P KemSK) (counter : Nat)
    (result : (((RawCtxMixedOwner.SourceSpec.Range query × Component.Records.RecordBeacon) × Frames) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((((Component.Records.beaconRecords reserve decode query).run storage).run past).run before))).run counter)) :
    beaconQueryCharge direction ordinal query storage + phaseAllowance direction ordinal result.1.1.1.2.1 ≤
      phaseAllowance direction ordinal storage.1 ∧ physicalTables result.1.2 = physicalTables before := by
  change result ∈ support ((simulateQ Known.compiler
    (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((Component.Records.beaconRecords reserve decode query storage).run past).run before))).run counter) at supported
  rcases storage with ⟨phase, attempts⟩
  cases phase with
  | inactive phase =>
    cases query <;>
      simp only [Component.Records.beaconRecords, RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler,
        StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
    all_goals subst result
    all_goals exact ⟨Nat.le_refl _, rfl⟩
  | established shell kernel =>
    rw [active_beacon_run kdf world stop direction ordinal reserve decode query shell kernel attempts past before counter] at supported
    simp only [support_map] at supported
    obtain ⟨actual, reached, rfl⟩ := supported
    have paid := compiled_owner_query_paid kdf world stop direction ordinal reserve shell.identityKeyId decode query
      (stored_beacon_owner shell kernel attempts) past before counter actual reached
    exact paid

/-- Actual physical lookup supplies the complete Beacon-step charge, including missing owners. -/
noncomputable def beaconStepCharge (direction : Direction) (ordinal : Nat) (owner : Nat)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (before : State n source P KemSK) : Nat :=
  match before.1.1.server.world.world.owners[owner]? with
  | none => 0
  | some phase => beaconQueryCharge direction ordinal query (phase, before.1.1.server.world.world.ownerRaw owner)

/-- The complete compiled physical Beacon step retains actual lookup/refusal/publication and its internally computed charge. -/
theorem compiled_beacon_step_bound
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.Records.beaconRecordStep reserve decode owner query).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (beaconStepCharge direction ordinal owner query before) := by
  change ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
    (Component.Records.beaconRecordStep reserve decode owner query before))).run counter).IsQueryBoundP _ _
  cases found : before.1.1.server.world.world.owners[owner]? with
  | none =>
    simp only [Component.Records.beaconRecordStep, found, simulateQ_pure, StateT.run_pure,
      beaconStepCharge]
    exact isQueryBoundP_pure _ _ _
  | some phase =>
    simp only [Component.Records.beaconRecordStep, found, simulateQ_map, StateT.run_map,
      isQueryBoundP_map_iff, beaconStepCharge]
    exact compiled_beacon_query_bound kdf world stop direction ordinal reserve decode query
      (phase, before.1.1.server.world.world.ownerRaw owner) [] before counter

/-- Same-current-state publication pays the whole physical owner-table allowance, with every frame/raw attempt retained. -/
theorem compiled_beacon_step_paid
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : State n source P KemSK) (counter : Nat)
    (result : (RawCtxMixedOwner.SourceSpec.Range query × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((Component.Records.beaconRecordStep reserve decode owner query).run before))).run counter)) :
    beaconStepCharge direction ordinal owner query before +
      recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world := by
  change result ∈ support ((simulateQ Known.compiler
    (simulateQ (evaluateCells kdf world stop direction ordinal)
      (Component.Records.beaconRecordStep reserve decode owner query before))).run counter) at supported
  cases found : before.1.1.server.world.world.owners[owner]? with
  | none =>
    simp only [Component.Records.beaconRecordStep, found, simulateQ_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at supported
    subst result
    simp only [beaconStepCharge, found, Nat.zero_add]
    exact Nat.le_refl _
  | some phase =>
    simp only [Component.Records.beaconRecordStep, found, simulateQ_map, StateT.run_map, support_map] at supported
    obtain ⟨actual, reached, rfl⟩ := supported
    have paid := compiled_beacon_query_paid kdf world stop direction ordinal reserve decode query
      (phase, before.1.1.server.world.world.ownerRaw owner) [] before counter actual reached
    have sameServer := congrArg Prod.fst paid.2
    have sameOwners := congrArg Prod.snd paid.2
    change actual.1.2.1.1.server.world.world.server = before.1.1.server.world.world.server at sameServer
    change actual.1.2.1.1.server.world.world.owners = before.1.1.server.world.world.owners at sameOwners
    have current := record_allowance_frame direction ordinal before.1.1.server.world.world
      actual.1.2.1.1.server.world.world sameServer sameOwners
    have actualFound : actual.1.2.1.1.server.world.world.owners[owner]? = some phase := by
      rw [sameOwners]
      exact found
    have totalPaid := record_allowance_owner_set direction ordinal actual.1.2.1.1.server.world.world
      owner phase actual.1.1.1.2.1
      (beaconQueryCharge direction ordinal query (phase, before.1.1.server.world.world.ownerRaw owner)) actualFound paid.1
    have published : recordAllowance direction ordinal
        (Component.Records.publishBeaconRecord owner actual.1.1.1.2 actual.1.1.2 actual.1.2).1.1.server.world.world =
        recordAllowance direction ordinal {actual.1.2.1.1.server.world.world with
          owners := actual.1.2.1.1.server.world.world.owners.set owner actual.1.1.1.2.1} := rfl
    simp only [beaconStepCharge, found]
    rw [published]
    exact totalPaid.trans_eq current

/-- Actual phase and send admission bound the local charge by its entering sender allowance. -/
theorem beacon_query_charge_le (direction : Direction) (ordinal : Nat)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (storage : Component.Records.RecordBeacon) :
    beaconQueryCharge direction ordinal query storage ≤ phaseAllowance direction ordinal storage.1 := by
  rcases storage with ⟨phase, attempts⟩
  cases phase with
  | inactive phase => exact Nat.le_refl 0
  | established shell kernel =>
    cases query with
    | inr raw => exact Nat.zero_le _
    | inl plaintext =>
      change (if plaintext.isEmpty then 0 else sendCharge direction ordinal
        (RawCtxChainSend.normalBegin kernel
          ⟨plaintext, shell.control.server_binding.identity_key_id, shell.identityKeyId,
            PqxdhRefinement.absBytes shell.associatedData⟩)) ≤ sendPotential direction ordinal kernel.send_chain
      split
      · exact Nat.zero_le _
      · exact normal_send_charge_le_potential direction ordinal kernel _

/-- Actual physical lookup bounds the step charge by the entire entering physical allowance. -/
theorem beacon_step_charge_le (direction : Direction) (ordinal : Nat) (owner : Nat)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (before : State n source P KemSK) :
    beaconStepCharge direction ordinal owner query before ≤ recordAllowance direction ordinal before.1.1.server.world.world := by
  cases found : before.1.1.server.world.world.owners[owner]? with
  | none =>
    simp only [beaconStepCharge, found]
    exact Nat.zero_le _
  | some phase =>
    have localBound := beacon_query_charge_le direction ordinal query
      (phase, before.1.1.server.world.world.ownerRaw owner)
    change beaconQueryCharge direction ordinal query (phase, before.1.1.server.world.world.ownerRaw owner) ≤
      phaseAllowance direction ordinal phase at localBound
    have member : phase ∈ before.1.1.server.world.world.owners := List.mem_of_getElem? found
    have mapped : phaseAllowance direction ordinal phase ∈
        before.1.1.server.world.world.owners.map (phaseAllowance direction ordinal) :=
      List.mem_map.mpr ⟨phase, member, rfl⟩
    have aggregate := List.le_sum_of_mem mapped
    simp only [beaconStepCharge, found, recordAllowance]
    omega

/-- The complete actual compiled Beacon step therefore inherits the physical allowance, with no supplied size or frame budget. -/
theorem compiled_beacon_step_potential_bound
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.Records.beaconRecordStep reserve decode owner query).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (recordAllowance direction ordinal before.1.1.server.world.world) :=
  (compiled_beacon_step_bound kdf world stop direction ordinal reserve decode owner query before counter).mono
    (beacon_step_charge_le direction ordinal owner query before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beaconQueryCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beaconQueryCharge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_query_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_query_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_query_paid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_query_paid

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beaconStepCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beaconStepCharge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_step_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_step_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_step_paid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_step_paid

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_query_charge_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_query_charge_le

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_step_charge_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_step_charge_le

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_step_potential_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_step_potential_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beaconQueryCharge includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ownerQueryCharge]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_query_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_query_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_query_paid includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_query_paid]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beaconStepCharge includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beaconQueryCharge]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_step_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_query_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_step_paid includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_allowance_owner_set]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_query_charge_le includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_charge_le_potential]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_step_charge_le includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_query_charge_le]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_step_potential_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_step_bound]
