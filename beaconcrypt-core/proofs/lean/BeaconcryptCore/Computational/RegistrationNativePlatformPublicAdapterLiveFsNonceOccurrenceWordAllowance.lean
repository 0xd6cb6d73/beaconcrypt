-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceLowAdaptive

/-! The actual Word dispatcher preserves its local invariant in every case. Its view, transcript read and KEM branches have zero selected sealing cost and preserve physical sender allowance while keeping real lower effects. Server and Beacon lifetime credits never replenish. These facts close the non-low leaves of the adaptive continuation proof without caller frame promises. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable {budget : PqxdhDeploymentInterface.Budget}

/-- The non-low Word leaves are the actual public view, transcript read and KEM read. -/
def wordOther : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Domain → Prop
  | .low _ _ => False
  | _ => True

private theorem word_view_physical_frame (before : State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle × State n source P KemSK)
    (supported : result ∈ support ((Component.viewWord).run before)) :
    physicalTables result.2 = physicalTables before := by
  simp only [Component.viewWord, Component.cellWork, viewQuery, StateT.run,
    simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  rfl

private theorem word_read_physical_frame
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK × State n source P KemSK)
    (supported : result ∈ support ((Component.readWord created credential target transcript request).run before)) :
    physicalTables result.2 = physicalTables before := by
  simp only [Component.readWord, Component.cellWork, readQuery, StateT.run,
    simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨reply, _, rfl⟩ := supported
  rfl

variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- Every actual Word query supplies the complete reached local invariant internally, retaining the SAME full reply and state. -/
theorem word_query_lifetime_invariant (query : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Domain)
    (before : State n source P KemSK) (held : LifetimeInvariant rootIndex before)
    (result : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.wordQueries cfg rootIndex target query).run before)) :
    LifetimeInvariant rootIndex result.2 :=
  ⟨word_query_root_state_invariant cfg rootIndex target query before held.1 result supported,
    word_query_atom_session_invariant cfg rootIndex target query before held.2.1 result supported,
    word_query_owner_handles cfg rootIndex target query before held.2.2 result supported⟩

/-- No actual Word query replenishes either directional lifetime credit; real provider and phase changes remain actual. -/
theorem word_query_lifetime_remaining (query : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Domain)
    (before : State n source P KemSK)
    (result : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.wordQueries cfg rootIndex target query).run before)) :
    serverDirectionalRemaining direction result.2 ≤ serverDirectionalRemaining direction before ∧
      beaconDirectionCredit direction * beaconOwnerCredit cfg.selected result.2.1.1.beacons ≤
        beaconDirectionCredit direction * beaconOwnerCredit cfg.selected before.1.1.beacons := by
  let work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) _ :=
    (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).query query
  have actual : result ∈ support ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before) := by
    simpa only [work, simulateQ_spec_query] using supported
  have server := word_program_server_birth_remaining cfg rootIndex target work before result actual
  have beacon := word_program_beacon_birth_remaining cfg rootIndex target work before result actual
  refine ⟨?_, Nat.mul_le_mul_left _ beacon⟩
  cases direction with
  | serverToBeacon => simpa [serverDirectionalRemaining] using server
  | beaconToServer => simp [serverDirectionalRemaining]

/-- Actual non-low Word callbacks retain both physical tables, including all genuine read/provider/absence effects. -/
theorem word_other_physical_frame (query : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Domain)
    (other : wordOther (source := source) (KemSK := KemSK) query)
    (before : State n source P KemSK)
    (result : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.wordQueries cfg rootIndex target query).run before)) :
    physicalTables result.2 = physicalTables before := by
  cases query with
  | view => exact word_view_physical_frame before result supported
  | low parsed query => cases other
  | read transcript request => exact word_read_physical_frame cfg.created cfg.credential target transcript request before result supported
  | kem handle =>
    exact finish_routed_physical_frame cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge false
      (.inr (.inl (.reveal handle))) before result supported

/-- Every actual view/read/KEM branch has selected sealing cost zero, independent of transcript, provider phase or byte aliases. -/
theorem compiled_word_other_selected_zero (query : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Domain)
    (other : wordOther (source := source) (KemSK := KemSK) query)
    (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.wordQueries cfg rootIndex target query).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  apply compiled_service_selected_class_bound
  cases query with
  | view => exact RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cell_work_class .seal viewQuery before
  | low parsed query => cases other
  | read transcript request =>
    exact RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cell_work_class .seal
      (readQuery cfg.created cfg.credential target transcript request) before
  | kem handle => exact RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.read_kem_class .seal cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle before

/-- The SAME actual compiled non-low Word result cannot replenish the combined allowance; no root, owner or alignment premise is needed here. -/
theorem compiled_word_other_lifetime_payment (query : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Domain)
    (other : wordOther (source := source) (KemSK := KemSK) query)
    (before : State n source P KemSK) (counter : Nat)
    (result : ((VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.wordQueries cfg rootIndex target query).run before))).run counter)) :
    lifetimeAllowance direction ordinal cfg.selected result.1.2 ≤ lifetimeAllowance direction ordinal cfg.selected before := by
  have actual := compiled_service_forward_support cfg.setup.source world stop direction ordinal _ counter result supported
  have framed := word_other_physical_frame cfg rootIndex target query other before result.1 actual
  have paid := record_allowance_frame direction ordinal before.1.1.server.world.world result.1.2.1.1.server.world.world
    (congrArg Prod.fst framed) (congrArg Prod.snd framed)
  have ⟨server, beacon⟩ := word_query_lifetime_remaining cfg rootIndex target direction query before result.1 actual
  unfold lifetimeAllowance
  omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.wordOther' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.wordOther

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.wordOther excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_lifetime_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_lifetime_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_lifetime_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_root_state_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_atom_session_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_owner_handles]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_lifetime_remaining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_lifetime_remaining

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_lifetime_remaining includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_server_birth_remaining, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_beacon_birth_remaining]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_other_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_other_physical_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_other_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_routed_physical_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.readWord]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_other_selected_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_other_selected_zero

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_other_selected_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_service_selected_class_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cell_work_class, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.read_kem_class]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_other_lifetime_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_other_lifetime_payment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_other_lifetime_payment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_other_physical_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_lifetime_remaining]
