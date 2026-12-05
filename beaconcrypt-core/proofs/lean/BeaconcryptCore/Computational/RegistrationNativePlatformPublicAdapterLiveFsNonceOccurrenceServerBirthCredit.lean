-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceFinishMethodAllowance

/-! Server directional birth has one shared remaining credit for the entire actual state, rather than a credit per token. Actual Build consumption closes all atom sessions, and arbitrary later Word work cannot replenish that credit or return another live selected-root Server token. Root/session invariants are internal controller obligations; this module does not claim whole physical accounting or global nonce exclusion. -/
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
open RegistrationNativeSecretWord (Word)
open PqxdhRecordLiftInterface PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I A : Type} {base : OracleSpec I}

/-- One proof-only shared Server birth credit remains until the actual atom-session state is closed. -/
noncomputable def serverBirthRemaining (before : State n source P KemSK) : Nat := by
  classical
  exact if AtomSessionsClosed before then 0 else 1

/-- The shared credit never exceeds one, independently of the number of handles or retained tokens. -/
theorem server_birth_remaining_le_one (before : State n source P KemSK) : serverBirthRemaining before ≤ 1 := by
  classical
  unfold serverBirthRemaining
  split <;> decide

/-- Zero shared credit is exactly the original internal provider-present/atom-free session condition. -/
theorem server_birth_remaining_zero (before : State n source P KemSK) :
    serverBirthRemaining before = 0 ↔ AtomSessionsClosed before := by
  classical
  simp [serverBirthRemaining]

/-- A live actual atom token requires the same shared remaining credit, without granting a credit per token. -/
theorem server_birth_remaining_atom (before : State n source P KemSK) (handle : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (found : before.1.1.server.sessions[handle]? = some (some ready)) (atom : ready.reference.word = Word.atom) :
    serverBirthRemaining before = 1 := by
  classical
  have openState : ¬ AtomSessionsClosed before := fun held => held.2 handle ready found atom
  simp only [serverBirthRemaining, ite_eq_right openState]

/-- The literal cold provider phase internally supplies the single initial shared credit. -/
theorem server_birth_remaining_cold (before : RegistrationNativeKemServerState.State n source × P) :
    serverBirthRemaining (cold (KemSK := KemSK) before) = 1 := by
  classical
  have openState : ¬ AtomSessionsClosed (cold (KemSK := KemSK) before) := by
    intro held
    exact held.1 rfl
  simp only [serverBirthRemaining, ite_eq_right openState]

/-- The actual selected native root map internally identifies the atom token using that shared credit. -/
theorem server_birth_remaining_selected_token (rootIndex : Nat) (before : State n source P KemSK)
    (held : RootStateInvariant rootIndex before) (handle : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (found : before.1.1.server.sessions[handle]? = some (some ready))
    (selected : before.1.1.roots ready.reference = CellService.Handle.root) :
    serverBirthRemaining before = 1 :=
  server_birth_remaining_atom before handle ready found (held.1 ready.reference selected)

variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

/-- Every actual adaptive Word program can retain or spend shared credit but cannot replenish it, including repeated raw Accept. -/
theorem word_program_server_birth_remaining
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before)) :
    serverBirthRemaining result.2 ≤ serverBirthRemaining before := by
  classical
  by_cases closed : AtomSessionsClosed before
  · have afterClosed := word_program_atom_sessions_closed cfg rootIndex target work before closed result supported
    rw [(server_birth_remaining_zero result.2).mpr afterClosed, (server_birth_remaining_zero before).mpr closed]
  · simpa only [serverBirthRemaining, ite_eq_right closed] using server_birth_remaining_le_one result.2

/-- A real selected-token typed Build spends the shared Server credit on its SAME full reached result. -/
theorem typed_build_selected_server_birth_spent (exposed : Bool) (handle : Nat) (application : Option (Slice U8))
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (roots : RootStateInvariant rootIndex before.2) (sessions : AtomSessionInvariant before.2)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (found : before.2.1.1.server.sessions[handle]? = some (some ready))
    (selected : before.2.1.1.roots ready.reference = CellService.Handle.root)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.build handle application)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.build handle application))).run before)) :
    serverBirthRemaining result.2.2 = 0 :=
  (server_birth_remaining_zero result.2.2).mpr
    (typed_build_atom_enters_closed cfg rootIndex exposed handle application before sessions ready found
      (roots.1 ready.reference selected) result supported)

/-- The selected-token call spends exactly the ONE shared credit, even when its later result refuses or fails. -/
theorem typed_build_selected_server_birth_debit (exposed : Bool) (handle : Nat) (application : Option (Slice U8))
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (roots : RootStateInvariant rootIndex before.2) (sessions : AtomSessionInvariant before.2)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (found : before.2.1.1.server.sessions[handle]? = some (some ready))
    (selected : before.2.1.1.roots ready.reference = CellService.Handle.root)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.build handle application)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.build handle application))).run before)) :
    serverBirthRemaining result.2.2 + 1 = serverBirthRemaining before.2 := by
  rw [typed_build_selected_server_birth_spent cfg rootIndex exposed handle application before roots sessions
    ready found selected result supported,
    server_birth_remaining_selected_token rootIndex before.2 roots handle ready found selected]

/-- After that actual Build, arbitrary later Word work still has zero shared Server birth credit. -/
theorem selected_build_then_word_server_birth_spent (exposed : Bool) (handle : Nat) (application : Option (Slice U8))
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (roots : RootStateInvariant rootIndex before.2) (sessions : AtomSessionInvariant before.2)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (found : before.2.1.1.server.sessions[handle]? = some (some ready))
    (selected : before.2.1.1.roots ready.reference = CellService.Handle.root)
    (built : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.build handle application)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (builtSupported : built ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.build handle application))).run before))
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ (Component.wordQueries cfg rootIndex target) work).run built.2.2)) :
    serverBirthRemaining result.2 = 0 := by
  have spent := typed_build_selected_server_birth_spent cfg rootIndex exposed handle application before roots sessions
    ready found selected built builtSupported
  have monotone := word_program_server_birth_remaining cfg rootIndex target work built.2.2 result supported
  rw [spent] at monotone
  exact Nat.eq_zero_of_le_zero monotone

/-- No later live Server token can point to the selected root after one actual consumption, even through arbitrary repeated raw Accept. -/
theorem selected_build_then_word_no_selected_token (exposed : Bool) (handle : Nat) (application : Option (Slice U8))
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (roots : RootStateInvariant rootIndex before.2) (sessions : AtomSessionInvariant before.2)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (found : before.2.1.1.server.sessions[handle]? = some (some ready))
    (selected : before.2.1.1.roots ready.reference = CellService.Handle.root)
    (built : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.build handle application)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (builtSupported : built ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.build handle application))).run before))
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ (Component.wordQueries cfg rootIndex target) work).run built.2.2))
    (laterHandle : Nat) (laterReady : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (laterFound : result.2.1.1.server.sessions[laterHandle]? = some (some laterReady)) :
    result.2.1.1.roots laterReady.reference ≠ CellService.Handle.root := by
  have spent := selected_build_then_word_server_birth_spent cfg rootIndex target exposed handle application before roots sessions
    ready found selected built builtSupported work result supported
  have afterRoots := typed_build_root_state_invariant cfg rootIndex exposed handle application before roots built builtSupported
  have laterRoots := word_program_root_state_invariant cfg rootIndex target work built.2.2 afterRoots result supported
  intro laterSelected
  have live := server_birth_remaining_selected_token rootIndex result.2 laterRoots laterHandle laterReady laterFound laterSelected
  rw [spent] at live
  cases live

/-- Whole-result compilation keeps the same original Word result and cannot replenish its shared Server credit. -/
theorem compiled_word_server_birth_remaining
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK) (counter : Nat)
    (result : (A × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before))).run counter)) :
    serverBirthRemaining result.1.2 ≤ serverBirthRemaining before :=
  word_program_server_birth_remaining cfg rootIndex target work before result.1
    (compiled_service_forward_support kdf world stop direction ordinal _ counter result supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverBirthRemaining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverBirthRemaining

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_remaining_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_remaining_le_one

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_remaining_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_remaining_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_remaining_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_remaining_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_remaining_cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_remaining_cold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_remaining_selected_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_remaining_selected_token

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_server_birth_remaining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_server_birth_remaining

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_selected_server_birth_spent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_selected_server_birth_spent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_selected_server_birth_debit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_selected_server_birth_debit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.selected_build_then_word_server_birth_spent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.selected_build_then_word_server_birth_spent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.selected_build_then_word_no_selected_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.selected_build_then_word_no_selected_token

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_server_birth_remaining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_server_birth_remaining

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverBirthRemaining excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_remaining_le_one excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_remaining_zero excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_remaining_atom excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_remaining_cold excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_remaining_selected_token includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_remaining_atom]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_server_birth_remaining includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_atom_sessions_closed]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_selected_server_birth_spent includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_atom_enters_closed]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_selected_server_birth_debit includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_selected_server_birth_spent]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.selected_build_then_word_server_birth_spent includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_server_birth_remaining]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.selected_build_then_word_no_selected_token includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_server_birth_remaining includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_service_forward_support]
