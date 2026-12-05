-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceRootWord

/-! Downstream source interpretation retains the entire original Word/client result and its internal root-table/memo invariant. Actual cold construction supplies the initial condition internally, for arbitrary upper queries and private state; no source inverse or client invariant is assumed. -/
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

/-- Source interpretation exposes the SAME entire original result and its reached root state. -/
theorem interpreted_word_root_state_invariant
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK) (held : RootStateInvariant rootIndex before) (sourceBefore : S)
    (result : (A × State n source P KemSK) × S)
    (supported : result ∈ support ((simulateQ interpretation
      ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before)).run sourceBefore)) :
    RootStateInvariant rootIndex result.1.2 :=
  word_program_root_state_invariant cfg rootIndex target work before held result.1
    (interpreted_full_result_support interpretation _ sourceBefore result supported)

/-- Arbitrary upper queries and private state retain the full actual root invariant under the same source. -/
theorem interpreted_upper_root_state_invariant
    (upper : QueryImpl upperSpec (StateT U
      (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (work : OracleComp upperSpec A) (upperBefore : U)
    (before : State n source P KemSK) (held : RootStateInvariant rootIndex before) (sourceBefore : S)
    (result : ((A × U) × State n source P KemSK) × S)
    (supported : result ∈ support ((simulateQ interpretation
      ((simulateQ (Component.wordQueries cfg rootIndex target)
        ((simulateQ upper work).run upperBefore)).run before)).run sourceBefore)) :
    RootStateInvariant rootIndex result.1.2 :=
  interpreted_word_root_state_invariant cfg rootIndex target interpretation
    ((simulateQ upper work).run upperBefore) before held sourceBefore result supported

/-- Actual cold construction closes the initial root premise internally and retains every result/state coordinate. -/
theorem cold_interpreted_upper_root_state_invariant
    (upper : QueryImpl upperSpec (StateT U
      (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (work : OracleComp upperSpec A) (upperBefore : U)
    (nativeBefore : RegistrationNativeKemServerState.State n source × P) (sourceBefore : S)
    (result : ((A × U) × State n source P KemSK) × S)
    (supported : result ∈ support ((simulateQ interpretation
      ((simulateQ (Component.wordQueries cfg rootIndex target)
        ((simulateQ upper work).run upperBefore)).run (cold nativeBefore))).run sourceBefore)) :
    RootStateInvariant rootIndex result.1.2 :=
  interpreted_upper_root_state_invariant cfg rootIndex target interpretation upper work upperBefore
    (cold nativeBefore) (root_state_cold rootIndex nativeBefore) sourceBefore result supported

/-- Any selected root in that same reached table has the actual nullary atom word, even with byte aliases. -/
theorem cold_interpreted_upper_atom_root
    (upper : QueryImpl upperSpec (StateT U
      (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (work : OracleComp upperSpec A) (upperBefore : U)
    (nativeBefore : RegistrationNativeKemServerState.State n source × P) (sourceBefore : S)
    (result : ((A × U) × State n source P KemSK) × S)
    (supported : result ∈ support ((simulateQ interpretation
      ((simulateQ (Component.wordQueries cfg rootIndex target)
        ((simulateQ upper work).run upperBefore)).run (cold nativeBefore))).run sourceBefore))
    (descriptor : RegistrationNativeSecretWord.Key)
    (selected : result.1.2.1.1.roots descriptor = CellService.Handle.root) :
    descriptor.word = RegistrationNativeSecretWord.Word.atom :=
  (cold_interpreted_upper_root_state_invariant cfg rootIndex target interpretation upper work upperBefore
    nativeBefore sourceBefore result supported).1 descriptor selected

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_upper_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_upper_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_interpreted_upper_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_interpreted_upper_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_interpreted_upper_atom_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_interpreted_upper_atom_root

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_root_state_invariant includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_root_state_invariant,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_full_result_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_upper_root_state_invariant includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_interpreted_upper_root_state_invariant includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_upper_root_state_invariant,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_state_cold]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_interpreted_upper_atom_root includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_interpreted_upper_root_state_invariant]
