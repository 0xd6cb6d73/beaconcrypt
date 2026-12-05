-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceBuildFrontendAllowance

/-! The complete Build method merges its actual returned frontend into the fresh reached Native. Its same-result selected charge and physical sender allowance share the chosen Server reference's credit. The later typed-controller join spends the existing single shared Server credit, rather than granting another budget to each token or repeated Accept call. -/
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
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
variable (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- The selected initial charge and total role credit come from the actual entering live token and root table. -/
noncomputable def serverBuildFunding (handle : Nat) (before : State n source P KemSK) : Nat × Nat :=
  match before.1.1.server.sessions[handle]? with
  | some (some ready) =>
    (serverBirthSealCharge direction ordinal (before.1.1.roots ready.reference),
      birthRoleCredit direction false (before.1.1.roots ready.reference))
  | _ => (0, 0)

/-- The actual initial charge never exceeds that token's role credit. -/
theorem server_build_charge_le_credit (handle : Nat) (before : State n source P KemSK) :
    (serverBuildFunding direction ordinal handle before).1 ≤ (serverBuildFunding direction ordinal handle before).2 := by
  unfold serverBuildFunding
  cases found : before.1.1.server.sessions[handle]? with
  | none => exact Nat.le_refl _
  | some selected => cases selected with
    | none => exact Nat.le_refl _
    | some ready => exact server_birth_charge_le_role direction ordinal (before.1.1.roots ready.reference)

private def buildRejoin (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK) : State n source P KemSK :=
  let current := maskNative before.1.1
  let committed := {current with server := withFrontend current.server front}
  ((maskNative committed, before.1.2), before.2)

/-- The actual fresh native/frontend commit retains BOTH reached physical tables, with all other effects left actual. -/
theorem build_rejoin_physical_frame (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK) :
    physicalTables (let current := maskNative before.1.1
      let committed := {current with server := withFrontend current.server front}
      ((maskNative committed, before.1.2), before.2)) = physicalTables before := rfl

private theorem build_taken_funding (handle : Nat) (before : State n source P KemSK) :
    (match (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle
      (frontendPart (maskNative before.1.1).server)).1 with
      | none => (0, 0)
      | some ready => (serverBirthSealCharge direction ordinal ((maskNative before.1.1).roots ready.reference),
        birthRoleCredit direction false ((maskNative before.1.1).roots ready.reference))) =
      serverBuildFunding direction ordinal handle before := by
  unfold serverBuildFunding
  cases found : before.1.1.server.sessions[handle]? with
  | none => simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take, frontendPart, maskNative, found]
  | some selected => cases selected with
    | none => simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take, frontendPart, maskNative, found]
    | some ready => simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take, frontendPart, maskNative, found]

private theorem compiled_build_method_run (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK) (counter : Nat) :
    (simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Build.build kdf decode allocation credential reservePeer helper writer handle application).run before))).run counter =
      (fun result => ((result.1.1.1, buildRejoin result.1.1.2 result.1.2), result.2)) <$>
        ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
          (((Build.frontend kdf decode allocation credential reservePeer helper writer handle application).run
            (frontendPart (maskNative before.1.1).server)).run
              ((maskNative before.1.1, before.1.2), before.2)))).run counter) := by
  rw [Build.build_run]
  simp only [bind_pure_comp, simulateQ_map, StateT.run_map]
  rfl

/-- The complete actual Build, including its fresh merge, has only the initial charge of its entering chosen token. -/
theorem compiled_build_method_birth_bound (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Build.build kdf decode allocation credential reservePeer helper writer handle application).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (serverBuildFunding direction ordinal handle before).1 := by
  rw [compiled_build_method_run, isQueryBoundP_map_iff]
  have bounded := compiled_build_frontend_birth_bound kdf world stop direction ordinal decode allocation credential reservePeer helper writer
    handle application (frontendPart (maskNative before.1.1).server) ((maskNative before.1.1, before.1.2), before.2) counter
  have funding := congrArg Prod.fst (build_taken_funding direction ordinal handle before)
  cases chosen : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle (frontendPart (maskNative before.1.1).server)).1 <;>
    simp only [chosen] at funding bounded <;> rw [← funding] <;> exact bounded

/-- The SAME actual merged Build result retains only the unspent part of that reference's role credit. -/
theorem compiled_build_method_sender_allowance (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK) (counter : Nat)
    (result : (Option (RustM (Option (U64 × alloc.vec.Vec U8))) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Build.build kdf decode allocation credential reservePeer helper writer handle application).run before))).run counter)) :
    recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world +
      ((serverBuildFunding direction ordinal handle before).2 - (serverBuildFunding direction ordinal handle before).1) := by
  rw [compiled_build_method_run, support_map] at supported
  obtain ⟨actual, queried, rfl⟩ := supported
  have paid := compiled_build_frontend_sender_allowance kdf world stop direction ordinal decode allocation credential reservePeer helper writer
    handle application (frontendPart (maskNative before.1.1).server) ((maskNative before.1.1, before.1.2), before.2) counter actual queried
  have frame := build_rejoin_physical_frame actual.1.1.2 actual.1.2
  have allowance := record_allowance_frame direction ordinal actual.1.2.1.1.server.world.world
    (buildRejoin actual.1.1.2 actual.1.2).1.1.server.world.world (congrArg Prod.fst frame) (congrArg Prod.snd frame)
  have funding := congrArg (fun pair : Nat × Nat => pair.2 - pair.1) (build_taken_funding direction ordinal handle before)
  rw [allowance]
  change recordAllowance direction ordinal actual.1.2.1.1.server.world.world ≤ _
  have entering : recordAllowance direction ordinal (maskNative before.1.1).server.world.world = recordAllowance direction ordinal before.1.1.server.world.world := rfl
  rw [entering] at paid
  cases chosen : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle (frontendPart (maskNative before.1.1).server)).1 <;>
    simp only [chosen] at funding paid <;> rw [← funding] <;> exact paid

/-- Initial selected charge plus SAME reached physical allowance are paid once by the entering token's Server role credit. -/
theorem compiled_build_method_birth_payment (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK) (counter : Nat)
    (result : (Option (RustM (Option (U64 × alloc.vec.Vec U8))) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Build.build kdf decode allocation credential reservePeer helper writer handle application).run before))).run counter)) :
    (serverBuildFunding direction ordinal handle before).1 + recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world + (serverBuildFunding direction ordinal handle before).2 := by
  have paid := compiled_build_method_sender_allowance kdf world stop direction ordinal decode allocation credential reservePeer helper writer
    handle application before counter result supported
  have split := server_build_charge_le_credit direction ordinal handle before
  calc
    _ ≤ (serverBuildFunding direction ordinal handle before).1 +
        (recordAllowance direction ordinal before.1.1.server.world.world +
          ((serverBuildFunding direction ordinal handle before).2 - (serverBuildFunding direction ordinal handle before).1)) := Nat.add_le_add_left paid _
    _ = _ := by rw [Nat.add_left_comm, Nat.add_sub_of_le split]

/-- Nonzero funding identifies the actual selected-root token and Server direction internally. -/
theorem server_build_credit_source (handle : Nat) (before : State n source P KemSK)
    (positive : (serverBuildFunding direction ordinal handle before).2 ≠ 0) :
    direction = .serverToBeacon ∧ ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      before.1.1.server.sessions[handle]? = some (some ready) ∧ before.1.1.roots ready.reference = CellService.Handle.root := by
  unfold serverBuildFunding at positive
  cases found : before.1.1.server.sessions[handle]? with
  | none => simp only [found, ne_eq, not_true_eq_false] at positive
  | some selected => cases selected with
    | none => simp only [found, ne_eq, not_true_eq_false] at positive
    | some ready =>
      simp only [found] at positive
      cases root : before.1.1.roots ready.reference with
      | root =>
        cases direction with
        | serverToBeacon => exact ⟨rfl, ready, rfl, root⟩
        | beaconToServer => simp [root, birthRoleCredit] at positive
      | lineage d i => simp only [root, birthRoleCredit, ne_eq, not_true_eq_false] at positive
      | known value => simp only [root, birthRoleCredit, ne_eq, not_true_eq_false] at positive

/-- The shared remaining Server credit contributes only in its actual sending direction. -/
noncomputable def serverDirectionalRemaining (before : State n source P KemSK) : Nat :=
  if direction = .serverToBeacon then serverBirthRemaining before else 0

variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (exposed : Bool)

/-- Typed Build's byte/reply conversion and original observation lift preserve the SAME selected-seal cap. -/
theorem compiled_typed_build_birth_bound (handle : Nat) (application : Option (Slice U8))
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.build handle application))).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (serverBuildFunding direction ordinal handle before.2).1 := by
  change ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
    ((Component.Commands.liftObserved (_ <$> Build.build cfg.setup.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
      cfg.allocation cfg.credential cfg.reservePeer cfg.helper cfg.writer handle application)).run before))).run counter).IsQueryBoundP _ _
  simp only [Component.Commands.lift_observed_run, StateT.run_map, simulateQ_map, Functor.map_map, isQueryBoundP_map_iff]
  exact compiled_build_method_birth_bound cfg.setup.source world stop direction ordinal
    RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential cfg.reservePeer cfg.helper cfg.writer
    handle application before.2 counter

/-- SAME observed typed Build result retains the joint initial-charge/physical payment after all original reply maps. -/
theorem compiled_typed_build_birth_payment (handle : Nat) (application : Option (Slice U8))
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat)
    (result : (RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.build handle application)) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.build handle application))).run before))).run counter)) :
    (serverBuildFunding direction ordinal handle before.2).1 + recordAllowance direction ordinal result.1.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world + (serverBuildFunding direction ordinal handle before.2).2 := by
  change result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
    ((Component.Commands.liftObserved (_ <$> Build.build cfg.setup.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
      cfg.allocation cfg.credential cfg.reservePeer cfg.helper cfg.writer handle application)).run before))).run counter) at supported
  simp only [Component.Commands.lift_observed_run, StateT.run_map, simulateQ_map, Functor.map_map, support_map] at supported
  obtain ⟨actual, queried, rfl⟩ := supported
  exact compiled_build_method_birth_payment cfg.setup.source world stop direction ordinal
    RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential cfg.reservePeer cfg.helper cfg.writer
    handle application before.2 counter actual queried

private theorem typed_build_remaining_monotone (handle : Nat) (application : Option (Slice U8))
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.build handle application)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.build handle application))).run before)) :
    serverBirthRemaining result.2.2 ≤ serverBirthRemaining before.2 := by
  classical
  by_cases closed : AtomSessionsClosed before.2
  · have afterClosed := typed_build_atom_sessions_closed cfg rootIndex exposed handle application before closed result supported
    rw [(server_birth_remaining_zero result.2.2).mpr afterClosed, (server_birth_remaining_zero before.2).mpr closed]
  · simpa only [serverBirthRemaining, ite_eq_right closed] using server_birth_remaining_le_one result.2.2

/-- Actual selected Build pays from the ONE shared Server credit on the SAME reached state, not a new token budget. -/
theorem compiled_typed_build_shared_payment (handle : Nat) (application : Option (Slice U8))
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat)
    (roots : RootStateInvariant rootIndex before.2) (sessions : AtomSessionInvariant before.2)
    (result : (RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.build handle application)) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.build handle application))).run before))).run counter)) :
    (serverBuildFunding direction ordinal handle before.2).1 + recordAllowance direction ordinal result.1.2.2.1.1.server.world.world +
      serverDirectionalRemaining direction result.1.2.2 ≤
        recordAllowance direction ordinal before.2.1.1.server.world.world + serverDirectionalRemaining direction before.2 := by
  have actual := compiled_service_forward_support cfg.setup.source world stop direction ordinal _ counter result supported
  have paid := compiled_typed_build_birth_payment world stop direction ordinal cfg rootIndex exposed handle application before counter result supported
  have monotone := typed_build_remaining_monotone cfg rootIndex exposed handle application before result.1 actual
  by_cases noCredit : (serverBuildFunding direction ordinal handle before.2).2 = 0
  · rw [noCredit, Nat.add_zero] at paid
    have directional : serverDirectionalRemaining direction result.1.2.2 ≤ serverDirectionalRemaining direction before.2 := by
      cases direction with
      | serverToBeacon => simpa only [serverDirectionalRemaining, ite_true] using monotone
      | beaconToServer => exact Nat.le_refl _
    exact Nat.add_le_add paid directional
  · obtain ⟨sending, ready, found, selected⟩ := server_build_credit_source direction ordinal handle before.2 noCredit
    subst direction
    have debit := typed_build_selected_server_birth_debit cfg rootIndex exposed handle application before roots sessions ready found selected result.1 actual
    have one : (serverBuildFunding .serverToBeacon ordinal handle before.2).2 = 1 := by
      simp [serverBuildFunding, found, selected, birthRoleCredit]
    rw [one] at paid
    simp only [serverDirectionalRemaining, ite_true]
    omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverBuildFunding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverBuildFunding

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverBuildFunding excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_build_charge_le_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_build_charge_le_credit

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_build_charge_le_credit excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_rejoin_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_rejoin_physical_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_rejoin_physical_frame excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_method_birth_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_method_birth_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_method_birth_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_frontend_birth_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_method_sender_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_method_sender_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_method_sender_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_frontend_sender_allowance, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_rejoin_physical_frame]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_method_birth_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_method_birth_payment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_method_birth_payment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_method_sender_allowance]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_build_credit_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_build_credit_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_build_credit_source excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverDirectionalRemaining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverDirectionalRemaining

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverDirectionalRemaining excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_build_birth_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_build_birth_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_build_birth_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_method_birth_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_build_birth_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_build_birth_payment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_build_birth_payment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_method_birth_payment]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_build_shared_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_build_shared_payment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_build_shared_payment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_build_birth_payment, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_selected_server_birth_debit]
