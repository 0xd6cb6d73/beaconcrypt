-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceOwnerTypedCommands
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentLowWord
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentWordDispatch

/-! Actual raw commands, views, arbitrary-transcript reads and optional provider reads preserve the native owner-handle range on the same complete returned state. -/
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

/-- Raw parsing and exact byte-result maps preserve the same reached owner range through all actual typed work. -/
theorem low_owner_handles (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n source P KemSK)
    (held : OwnerHandles before.1.1.beacons before.1.2.1.1.keys.length)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option CellService.Handle)) × State n source P KemSK)
    (supported : result ∈ support ((Component.Commands.lowQueries cfg rootIndex parsed query).run before)) :
    OwnerHandles result.2.1.1.beacons result.2.1.2.1.1.keys.length := by
  simp only [Component.Commands.lowQueries, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact typed_program_owner_handles cfg rootIndex _ _ ([], before) held actual actualSupported

omit [AdapterSealPrimitive.Operations] in
/-- The actual masked public view retains owners and provider on its full result, with all other real state intact. -/
theorem view_owner_provider_frame (before : State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle × State n source P KemSK)
    (supported : result ∈ support ((Component.viewWord).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [Component.viewWord, Component.cellWork, viewQuery, StateT.run,
    simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact ⟨rfl, rfl⟩

omit [AdapterSealPrimitive.Operations] in
/-- Every actual transcript/policy disclosure retains owners and provider on the same supported full result. -/
theorem read_owner_provider_frame
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK × State n source P KemSK)
    (supported : result ∈ support ((Component.readWord created credential target transcript request).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [Component.readWord, Component.cellWork, readQuery, StateT.run,
    simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨reply, _, rfl⟩ := supported
  exact ⟨rfl, rfl⟩

/-- The optional original KEM reveal retains the native owners and extends the same actual provider internally. -/
theorem read_kem_owner_handles (handle : Nat) (before : State n source P KemSK)
    (held : OwnerHandles before.1.1.beacons before.1.2.1.1.keys.length)
    (result : Option KemSK × State n source P KemSK)
    (supported : result ∈ support ((Component.readKem cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle).run before)) :
    OwnerHandles result.2.1.1.beacons result.2.1.2.1.1.keys.length := by
  change result ∈ support ((Component.routedKem cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge false
    (.inr (.inl (.reveal handle)))).run before) at supported
  have owners := component_routed_owner_frame cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge false
    (.inr (.inl (.reveal handle))) before result supported
  have provider := component_provider_extends cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge false
    (.inr (.inl (.reveal handle))) before result supported
  exact owner_handles_transport before result.2 held
    (congrArg (fun xs => xs.map RegistrationNativeBeaconFrontend.Owner.kemHandle) owners) provider

/-- The complete original four-way Word dispatcher supplies every owner-range case internally. -/
theorem word_query_owner_handles
    (query : (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK).Domain)
    (before : State n source P KemSK)
    (held : OwnerHandles before.1.1.beacons before.1.2.1.1.keys.length)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.wordQueries cfg rootIndex target query).run before)) :
    OwnerHandles result.2.1.1.beacons result.2.1.2.1.1.keys.length := by
  cases query with
  | view =>
    have frame := view_owner_provider_frame before result supported
    simpa only [frame.1, frame.2] using held
  | low parsed query => exact low_owner_handles cfg rootIndex parsed query before held result supported
  | read transcript request =>
    have frame := read_owner_provider_frame target cfg.created cfg.credential transcript request before result supported
    simpa only [frame.1, frame.2] using held
  | kem handle => exact read_kem_owner_handles cfg handle before held result supported

/-- Arbitrary adaptive actual Word programs preserve local owner range on the SAME full result/state. -/
theorem word_program_owner_handles
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK)
    (held : OwnerHandles before.1.1.beacons before.1.2.1.1.keys.length)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before)) :
    OwnerHandles result.2.1.1.beacons result.2.1.2.1.1.keys.length := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    exact ih reply middle (word_query_owner_handles cfg rootIndex target query before held (reply, middle) queried) result continued

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.low_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.low_owner_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.view_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.view_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_kem_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_kem_owner_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_owner_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_owner_handles

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.low_owner_handles includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_program_owner_handles]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.view_owner_provider_frame includes [support_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_owner_provider_frame includes [simulateQ_bind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_kem_owner_handles includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_routed_owner_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_extends,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_transport]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_owner_handles includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.low_owner_handles,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_owner_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.read_kem_owner_handles]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_owner_handles includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_owner_handles]
