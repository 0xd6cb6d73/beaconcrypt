-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceSessionWord

/-! Downstream source interpretation retains the entire original Word/client result and its internal session/provider condition. Actual cold construction supplies the initial condition internally, for arbitrary upper queries and private state; no source inverse or client invariant is assumed. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I A U S J K : Type}
variable {base : OracleSpec I} {upperSpec : OracleSpec J} {targetSpec : OracleSpec K}
variable {budget : PqxdhDeploymentInterface.Budget}
variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (interpretation : QueryImpl ServiceSpec (StateT S (OracleComp targetSpec)))

/-- Source interpretation exposes the SAME entire original result and its reached session condition. -/
theorem interpreted_word_atom_session_invariant
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK) (held : AtomSessionInvariant before) (sourceBefore : S)
    (result : (A × State n source P KemSK) × S)
    (supported : result ∈ support ((simulateQ interpretation
      ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before)).run sourceBefore)) :
    AtomSessionInvariant result.1.2 :=
  word_program_atom_session_invariant cfg rootIndex target work before held result.1
    (interpreted_full_result_support interpretation _ sourceBefore result supported)

/-- Arbitrary upper queries and private state retain the full actual session invariant under the same source. -/
theorem interpreted_upper_atom_session_invariant
    (upper : QueryImpl upperSpec (StateT U
      (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (work : OracleComp upperSpec A) (upperBefore : U)
    (before : State n source P KemSK) (held : AtomSessionInvariant before) (sourceBefore : S)
    (result : ((A × U) × State n source P KemSK) × S)
    (supported : result ∈ support ((simulateQ interpretation
      ((simulateQ (Component.wordQueries cfg rootIndex target)
        ((simulateQ upper work).run upperBefore)).run before)).run sourceBefore)) :
    AtomSessionInvariant result.1.2 :=
  interpreted_word_atom_session_invariant cfg rootIndex target interpretation
    ((simulateQ upper work).run upperBefore) before held sourceBefore result supported

/-- Actual cold construction closes the initial session premise internally and retains every result/state coordinate. -/
theorem cold_interpreted_upper_atom_session_invariant
    (upper : QueryImpl upperSpec (StateT U
      (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (work : OracleComp upperSpec A) (upperBefore : U)
    (nativeBefore : RegistrationNativeKemServerState.State n source × P) (sourceBefore : S)
    (result : ((A × U) × State n source P KemSK) × S)
    (supported : result ∈ support ((simulateQ interpretation
      ((simulateQ (Component.wordQueries cfg rootIndex target)
        ((simulateQ upper work).run upperBefore)).run (cold nativeBefore))).run sourceBefore)) :
    AtomSessionInvariant result.1.2 :=
  interpreted_upper_atom_session_invariant cfg rootIndex target interpretation upper work upperBefore
    (cold nativeBefore) (atom_session_cold nativeBefore) sourceBefore result supported

/-- Actual cold initialization and the same complete interpreted run internally ensure unique present atom sessions. -/
theorem cold_interpreted_upper_unique_atom_session
    (upper : QueryImpl upperSpec (StateT U
      (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (work : OracleComp upperSpec A) (upperBefore : U)
    (nativeBefore : RegistrationNativeKemServerState.State n source × P) (sourceBefore : S)
    (result : ((A × U) × State n source P KemSK) × S)
    (supported : result ∈ support ((simulateQ interpretation
      ((simulateQ (Component.wordQueries cfg rootIndex target)
        ((simulateQ upper work).run upperBefore)).run (cold nativeBefore))).run sourceBefore))
    : UniqueAtomSessions result.1.2.1.1.server.sessions :=
  (cold_interpreted_upper_atom_session_invariant cfg rootIndex target interpretation upper work upperBefore
    nativeBefore sourceBefore result supported).1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_upper_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_upper_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_interpreted_upper_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_interpreted_upper_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_interpreted_upper_unique_atom_session' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_interpreted_upper_unique_atom_session

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_atom_session_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_full_result_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_upper_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_interpreted_upper_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_upper_atom_session_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_session_cold]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_interpreted_upper_unique_atom_session includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_interpreted_upper_atom_session_invariant]
