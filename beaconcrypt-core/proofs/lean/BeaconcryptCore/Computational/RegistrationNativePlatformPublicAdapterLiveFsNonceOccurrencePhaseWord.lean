-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrencePhaseCommands

/-! Original raw parsing, arbitrary-transcript disclosure and complete adaptive Word execution advance each existing native owner on its same handle and position. A terminal owner consequently cannot return to the pending rank. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A E I : Type} {base : OracleSpec I}
variable {budget : PqxdhDeploymentInterface.Budget}
variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

/-- Raw parsing and exact byte-result maps preserve the same reached owner phase progression through all actual typed work. -/
theorem low_owner_forward (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option CellService.Handle)) × State n source P KemSK)
    (supported : result ∈ support ((Component.Commands.lowQueries cfg rootIndex parsed query).run before)) :
    OwnersAdvance before.1.1.beacons result.2.1.1.beacons := by
  simp only [Component.Commands.lowQueries, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact typed_program_owner_forward cfg rootIndex _ _ ([], before) actual actualSupported

/-- The optional original KEM reveal retains the native owners and extends the same actual provider internally. -/
theorem read_kem_owner_forward (handle : Nat) (before : State n source P KemSK)
    (result : Option KemSK × State n source P KemSK)
    (supported : result ∈ support ((Component.readKem cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle).run before)) :
    OwnersAdvance before.1.1.beacons result.2.1.1.beacons := by
  change result ∈ support ((Component.routedKem cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge false
    (.inr (.inl (.reveal handle)))).run before) at supported
  have owners := component_routed_owner_frame cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge false
    (.inr (.inl (.reveal handle))) before result supported
  rw [owners]
  exact owners_advance_refl _

/-- The complete original four-way Word dispatcher supplies every owner-phase case internally. -/
theorem word_query_owner_forward
    (query : (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK).Domain)
    (before : State n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.wordQueries cfg rootIndex target query).run before)) :
    OwnersAdvance before.1.1.beacons result.2.1.1.beacons := by
  cases query with
  | view =>
    have frame := view_owner_provider_frame before result supported
    rw [frame.1]
    exact owners_advance_refl _
  | low parsed query => exact low_owner_forward cfg rootIndex parsed query before result supported
  | read transcript request =>
    have frame := read_owner_provider_frame target cfg.created cfg.credential transcript request before result supported
    rw [frame.1]
    exact owners_advance_refl _
  | kem handle => exact read_kem_owner_forward cfg handle before result supported

/-- Arbitrary adaptive actual Word programs preserve local owner phase progression on the SAME full result/state. -/
theorem word_program_owner_forward
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before)) :
    OwnersAdvance before.1.1.beacons result.2.1.1.beacons := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact owners_advance_refl _
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    exact owners_advance_trans before.1.1.beacons middle.1.1.beacons result.2.1.1.beacons
      (word_query_owner_forward cfg rootIndex target query before (reply, middle) queried)
      (ih reply middle result continued)

/-- Actual adaptive Word execution never moves an existing terminal owner back to the pending phase. -/
theorem word_program_terminal_owner
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (found : before.1.1.beacons[index]? = some owner) (terminal : phaseRank owner.phase = 2)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before)) :
    ∃ reached, result.2.1.1.beacons[index]? = some reached ∧ reached.kemHandle = owner.kemHandle ∧
      phaseRank reached.phase = 2 := by
  obtain ⟨reached, reachedAt, step⟩ := word_program_owner_forward cfg rootIndex target work before result supported index owner found
  exact ⟨reached, reachedAt, step.1, owner_step_terminal_rank owner reached terminal step⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.low_owner_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.low_owner_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_kem_owner_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_kem_owner_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_owner_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_owner_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_owner_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_owner_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_terminal_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_terminal_owner

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.low_owner_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_program_owner_forward]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_kem_owner_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_routed_owner_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_owner_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.low_owner_forward, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_kem_owner_forward, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_owner_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_owner_forward, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_trans]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_terminal_owner includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_owner_forward, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_terminal_rank]
