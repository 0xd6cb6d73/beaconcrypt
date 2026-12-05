-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceClosedWord

/-! Consuming the actual unique atom-bearing Build token enters an internal closed session state, derived from the original startup invariant. Arbitrary later Word/upper source interpretation preserves this full reached state; cold is not claimed closed and no endpoint freshness or source certificate is assumed. -/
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
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I A U S J K : Type}
variable {base : OracleSpec I} {upperSpec : OracleSpec J} {targetSpec : OracleSpec K}
variable {budget : PqxdhDeploymentInterface.Budget}
variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (interpretation : QueryImpl ServiceSpec (StateT S (OracleComp targetSpec)))

/-- Source interpretation exposes the SAME entire original result and its reached session condition. -/
theorem interpreted_word_atom_sessions_closed
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK) (held : AtomSessionsClosed before) (sourceBefore : S)
    (result : (A × State n source P KemSK) × S)
    (supported : result ∈ support ((simulateQ interpretation
      ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before)).run sourceBefore)) :
    AtomSessionsClosed result.1.2 :=
  word_program_atom_sessions_closed cfg rootIndex target work before held result.1
    (interpreted_full_result_support interpretation _ sourceBefore result supported)

/-- Arbitrary upper queries and private state retain the full actual session invariant under the same source. -/
theorem interpreted_upper_atom_sessions_closed
    (upper : QueryImpl upperSpec (StateT U
      (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (work : OracleComp upperSpec A) (upperBefore : U)
    (before : State n source P KemSK) (held : AtomSessionsClosed before) (sourceBefore : S)
    (result : ((A × U) × State n source P KemSK) × S)
    (supported : result ∈ support ((simulateQ interpretation
      ((simulateQ (Component.wordQueries cfg rootIndex target)
        ((simulateQ upper work).run upperBefore)).run before)).run sourceBefore)) :
    AtomSessionsClosed result.1.2 :=
  interpreted_word_atom_sessions_closed cfg rootIndex target interpretation
    ((simulateQ upper work).run upperBefore) before held sourceBefore result supported

omit [AdapterSealPrimitive.Operations] in
/-- The actual complete Build consuming its atom token internally supplies the closed-state transition. -/
theorem build_atom_enters_closed (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK)
    (held : AtomSessionInvariant before)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (found : before.1.1.server.sessions[handle]? = some (some selected))
    (atom : selected.reference.word = RegistrationNativeSecretWord.Word.atom)
    (result : Option (RustM (Option (U64 × alloc.vec.Vec U8))) × State n source P KemSK)
    (supported : result ∈ support ((Build.build crypto decode allocation credential reservePeer helper writer handle application).run before)) :
    AtomSessionsClosed result.2 := by
  have present : before.1.2.1.2 ≠ none := by
    intro absent
    exact held.2 absent handle selected found atom
  have framed := build_owner_provider_frame crypto decode allocation credential reservePeer helper writer handle application before result supported
  constructor
  · rw [framed.2]
    exact present
  · exact build_atom_clears_atom_sessions crypto decode allocation credential reservePeer helper writer handle application
      before selected found atom held.1 result supported

/-- The real typed Build enters that same closed state after consuming its actual atom reference token. -/
theorem typed_build_atom_enters_closed (exposed : Bool)
    (handle : Nat) (application : Option (Slice U8))
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (found : before.2.1.1.server.sessions[handle]? = some (some selected))
    (atom : selected.reference.word = RegistrationNativeSecretWord.Word.atom)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.build handle application)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.build handle application))).run before)) :
    AtomSessionsClosed result.2.2 := by
  change result ∈ support ((Component.Commands.liftObserved (_ <$> Build.build cfg.setup.source
    RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential
      cfg.reservePeer cfg.helper cfg.writer handle application)).run before) at supported
  simp only [Component.Commands.lift_observed_run, StateT.run_map, Functor.map_map, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact build_atom_enters_closed cfg.setup.source
    RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential
      cfg.reservePeer cfg.helper cfg.writer handle application before.2 held selected found atom actual actualSupported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_atom_sessions_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_atom_sessions_closed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_upper_atom_sessions_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_upper_atom_sessions_closed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_atom_enters_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_atom_enters_closed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_atom_enters_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_atom_enters_closed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_atom_sessions_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_atom_sessions_closed, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_full_result_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_upper_atom_sessions_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_atom_sessions_closed]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_atom_enters_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_atom_clears_atom_sessions, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_atom_enters_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_atom_enters_closed]
