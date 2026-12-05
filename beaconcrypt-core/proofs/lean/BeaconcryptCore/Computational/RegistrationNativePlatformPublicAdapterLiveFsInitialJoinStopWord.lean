-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoinStopInvariant
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopReads
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietDispatch
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopStack
/-! The actual Word handler supplies non-read tracker freedom and completed-read safety. Exact stack reassociation retains the same initial client, private Word state and tracking bit. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply track)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open ratchet (RatchetChain)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Value : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : World) (lower upper : Direction → Nat)

/-- An actual non-read Word request preserves precisely the entering tracking bit. -/
theorem initial_word_tracker_free
    (query : (VSpec Handle (List (Option Handle)) source KemSK).Domain) (allowed : NonRead query)
    (before : StateH n source P KemSK × Bool)
    (result : (VSpec Handle (List (Option Handle)) source KemSK).Range query × (StateH n source P KemSK × Bool))
    (supported : result ∈ support ((stack (wordH cfg rootIndex target)
      (track (prot upper) (impl cfg.setup.source world lower + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)) query).run before)) :
    result.2.2 = before.2 := by
  rw [stack_apply, track_quiet upper (impl cfg.setup.source world lower + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins) _
    (word_quiet cfg rootIndex target query allowed before.1) before.2] at supported
  simp only [Functor.map_map] at supported
  obtain ⟨actual, _, same⟩ := mem_support_map_peel _ _ supported
  rw [same]
/-- A completed lower run returns a protected chain or reports its policy/stop branch. -/
theorem initial_word_read_lower
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateH n source P KemSK × Bool)
    (result : ReadReply source KemSK × (StateH n source P KemSK × Bool))
    (supported : result ∈ support ((stack (wordH cfg rootIndex target)
      (track (prot upper) (impl cfg.setup.source world lower + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins))
      (.read transcript request)).run before)) :
    ReadSafe (ProtectedValue cfg.setup.source world upper) before.2 result.2.2 result.1 := by
  rw [stack_apply] at supported
  obtain ⟨actual, present, same⟩ := mem_support_map_peel _ _ supported
  rw [same]
  exact read_lower_safe cfg.setup.source world lower upper cfg.created cfg.credential target
    transcript request before.1 before.2 actual present

/-- Under the upper schedule an entered protected read can only report policy or stop. -/
theorem initial_word_read_upper
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateH n source P KemSK × Bool)
    (result : ReadReply source KemSK × (StateH n source P KemSK × Bool))
    (supported : result ∈ support ((stack (wordH cfg rootIndex target)
      (track (prot upper) (impl cfg.setup.source world upper + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins))
      (.read transcript request)).run before)) :
    ReadSafe (fun _ => False) before.2 result.2.2 result.1 := by
  rw [stack_apply] at supported
  obtain ⟨actual, present, same⟩ := mem_support_map_peel _ _ supported
  rw [same]
  exact read_upper_safe cfg.setup.source world upper cfg.created cfg.credential target
    transcript request before.1 before.2 actual present
/-- Lower tracking preserves the initial invariant on the same full adaptive run. -/
theorem initial_tracked_program_lower
    (lastOf : List (Option Handle) → Option Handle) (refused : Option Nat) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
      (source := source) (KemSK := KemSK)) Value)
    (client : StateGI Handle source KemSK) (before : StateH n source P KemSK × Bool)
    (prior : ClientInv (ProtectedValue cfg.setup.source world upper) client.core before.2)
    (result : (Value × (StateGI Handle source KemSK × StateH n source P KemSK)) × Bool)
    (supported : result ∈ support ((simulateQ
      (track (prot upper) (impl cfg.setup.source world lower + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins))
      ((simulateQ (stack (initialG lastOf refused bit) (wordH cfg rootIndex target)) work).run
        (client, before.1))).run before.2)) :
    ClientInv (ProtectedValue cfg.setup.source world upper) result.1.2.1.core result.2 := by
  rw [tracked_program_associate] at supported
  obtain ⟨actual, present, same⟩ := mem_support_map_peel _ _ supported
  rw [same]
  exact initial_stop_program_inv _
    (initial_word_tracker_free cfg rootIndex target world lower upper)
    (ProtectedValue cfg.setup.source world upper)
    (initial_word_read_lower cfg rootIndex target world lower upper)
    lastOf refused bit work client before prior actual present

/-- Upper tracking preserves the same invariant with no returned protected value. -/
theorem initial_tracked_program_upper
    (lastOf : List (Option Handle) → Option Handle) (refused : Option Nat) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
      (source := source) (KemSK := KemSK)) Value)
    (client : StateGI Handle source KemSK) (before : StateH n source P KemSK × Bool)
    (prior : ClientInv (fun _ => False) client.core before.2)
    (result : (Value × (StateGI Handle source KemSK × StateH n source P KemSK)) × Bool)
    (supported : result ∈ support ((simulateQ
      (track (prot upper) (impl cfg.setup.source world upper + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins))
      ((simulateQ (stack (initialG lastOf refused bit) (wordH cfg rootIndex target)) work).run
        (client, before.1))).run before.2)) :
    ClientInv (fun _ => False) result.1.2.1.core result.2 := by
  rw [tracked_program_associate] at supported
  obtain ⟨actual, present, same⟩ := mem_support_map_peel _ _ supported
  rw [same]
  exact initial_stop_program_inv _
    (initial_word_tracker_free cfg rootIndex target world upper upper)
    (fun _ => False) (initial_word_read_upper cfg rootIndex target world upper)
    lastOf refused bit work client before prior actual present
#guard_full_output_values initial_word_tracker_free includes [track_quiet, word_quiet]
#guard_full_output_values initial_word_read_lower includes [read_lower_safe]
#guard_full_output_values initial_word_read_upper includes [read_upper_safe]
#guard_full_output_values initial_tracked_program_lower includes [initial_stop_program_inv, initial_word_read_lower, tracked_program_associate]
#guard_full_output_values initial_tracked_program_upper includes [initial_stop_program_inv, initial_word_read_upper, tracked_program_associate]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_word_tracker_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_word_tracker_free
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_word_read_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_word_read_lower
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_word_read_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_word_read_upper
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_tracked_program_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_tracked_program_lower
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_tracked_program_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_tracked_program_upper
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
