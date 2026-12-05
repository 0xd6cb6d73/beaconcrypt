-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceClosedSource

/-! The real consuming typed Build followed by arbitrary later Word/upper work cannot recreate an atom-bearing stored token. The source-interpreted form keeps the same entire prefix result and its reached source state for the continuation; this is an internal token recurrence fact, separate from physical nonce selection. -/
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

/-- After its actual atom-token consumption, arbitrary later complete Word work has no present atom reference token. -/
theorem consumed_atom_absent_after_word (exposed : Bool) (handle : Nat) (application : Option (Slice U8))
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (found : before.2.1.1.server.sessions[handle]? = some (some selected))
    (atom : selected.reference.word = RegistrationNativeSecretWord.Word.atom)
    (built : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.build handle application)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (builtSupported : built ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.build handle application))).run before))
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ (Component.wordQueries cfg rootIndex target) work).run built.2.2)) :
    AtomFreeSessions result.2.1.1.server.sessions :=
  (word_program_atom_sessions_closed cfg rootIndex target work built.2.2
    (typed_build_atom_enters_closed cfg rootIndex exposed handle application before held selected found atom built builtSupported)
    result supported).2

/-- The same actual interpreted Build and reached source feed arbitrary later upper work, retaining every result/state coordinate. -/
theorem consumed_atom_absent_after_interpreted_upper
    (exposed : Bool) (handle : Nat) (application : Option (Slice U8))
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (found : before.2.1.1.server.sessions[handle]? = some (some selected))
    (atom : selected.reference.word = RegistrationNativeSecretWord.Word.atom)
    (sourceBefore : S)
    (built : (RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.build handle application)) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × S)
    (builtSupported : built ∈ support ((simulateQ interpretation
      ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.build handle application))).run before)).run sourceBefore))
    (upper : QueryImpl upperSpec (StateT U
      (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (work : OracleComp upperSpec A) (upperBefore : U)
    (result : ((A × U) × State n source P KemSK) × S)
    (supported : result ∈ support ((simulateQ interpretation
      ((simulateQ (Component.wordQueries cfg rootIndex target)
        ((simulateQ upper work).run upperBefore)).run built.1.2.2)).run built.2)) :
    AtomFreeSessions result.1.2.1.1.server.sessions := by
  have original := interpreted_full_result_support interpretation _ sourceBefore built builtSupported
  have entered := typed_build_atom_enters_closed cfg rootIndex exposed handle application before held
    selected found atom built.1 original
  exact (interpreted_upper_atom_sessions_closed cfg rootIndex target interpretation upper work upperBefore
    built.1.2.2 entered built.2 result supported).2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.consumed_atom_absent_after_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.consumed_atom_absent_after_word
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.consumed_atom_absent_after_interpreted_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.consumed_atom_absent_after_interpreted_upper

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.consumed_atom_absent_after_word includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_atom_enters_closed, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_atom_sessions_closed]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.consumed_atom_absent_after_interpreted_upper includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_full_result_support, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_atom_enters_closed, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_upper_atom_sessions_closed]
