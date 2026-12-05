-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrencePhaseWord

/-! Forward support of downstream interpretation retains the entire original Word result. This transports actual owner phases and packet-origin owner ranges through arbitrary upper private state without a source inverse or an extra client condition. -/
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

/-- Erasing only the separate interpreter state exposes support of the SAME entire original result. -/
theorem interpreted_full_result_support {L B : Type} {spec : OracleSpec L}
    (interpretation : QueryImpl spec (StateT S (OracleComp targetSpec))) (work : OracleComp spec B)
    (sourceBefore : S) (result : B × S)
    (supported : result ∈ support ((simulateQ interpretation work).run sourceBefore)) :
    result.1 ∈ support work := by
  have erased : result.1 ∈ support ((simulateQ interpretation work).run' sourceBefore) := by
    change result.1 ∈ support (Prod.fst <$> (simulateQ interpretation work).run sourceBefore)
    rw [support_map]
    exact ⟨result, supported, rfl⟩
  exact support_simulateQ_run'_subset interpretation work sourceBefore erased

variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (interpretation : QueryImpl ServiceSpec (StateT S (OracleComp targetSpec)))

/-- Actual complete Word phase transport survives any downstream interpretation with its same full result. -/
theorem interpreted_word_owner_forward
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK) (sourceBefore : S)
    (result : (A × State n source P KemSK) × S)
    (supported : result ∈ support ((simulateQ interpretation
      ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before)).run sourceBefore)) :
    OwnersAdvance before.1.1.beacons result.1.2.1.1.beacons :=
  word_program_owner_forward cfg rootIndex target work before result.1
    (interpreted_full_result_support interpretation _ sourceBefore result supported)

/-- The local owner range is transported on the SAME Word/source tuple, with no reset of either state. -/
theorem interpreted_word_owner_handles
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK)
    (held : OwnerHandles before.1.1.beacons before.1.2.1.1.keys.length) (sourceBefore : S)
    (result : (A × State n source P KemSK) × S)
    (supported : result ∈ support ((simulateQ interpretation
      ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before)).run sourceBefore)) :
    OwnerHandles result.1.2.1.1.beacons result.1.2.1.2.1.1.keys.length :=
  word_program_owner_handles cfg rootIndex target work before held result.1
    (interpreted_full_result_support interpretation _ sourceBefore result supported)

/-- Arbitrary upper queries and private state are actual Word syntax, and retain its same full forward owners. -/
theorem interpreted_upper_owner_forward
    (upper : QueryImpl upperSpec (StateT U
      (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (work : OracleComp upperSpec A) (upperBefore : U)
    (before : State n source P KemSK) (sourceBefore : S)
    (result : ((A × U) × State n source P KemSK) × S)
    (supported : result ∈ support ((simulateQ interpretation
      ((simulateQ (Component.wordQueries cfg rootIndex target)
        ((simulateQ upper work).run upperBefore)).run before)).run sourceBefore)) :
    OwnersAdvance before.1.1.beacons result.1.2.1.1.beacons :=
  interpreted_word_owner_forward cfg rootIndex target interpretation
    ((simulateQ upper work).run upperBefore) before sourceBefore result supported

/-- A local terminal owner remains terminal through the actual adaptive upper run and its downstream source. -/
theorem interpreted_upper_terminal_owner
    (upper : QueryImpl upperSpec (StateT U
      (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (work : OracleComp upperSpec A) (upperBefore : U)
    (before : State n source P KemSK) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (found : before.1.1.beacons[index]? = some owner) (terminal : phaseRank owner.phase = 2)
    (sourceBefore : S) (result : ((A × U) × State n source P KemSK) × S)
    (supported : result ∈ support ((simulateQ interpretation
      ((simulateQ (Component.wordQueries cfg rootIndex target)
        ((simulateQ upper work).run upperBefore)).run before)).run sourceBefore)) :
    ∃ reached, result.1.2.1.1.beacons[index]? = some reached ∧ reached.kemHandle = owner.kemHandle ∧
      phaseRank reached.phase = 2 := by
  obtain ⟨reached, reachedAt, step⟩ := interpreted_upper_owner_forward cfg rootIndex target interpretation
    upper work upperBefore before sourceBefore result supported index owner found
  exact ⟨reached, reachedAt, step.1, owner_step_terminal_rank owner reached terminal step⟩

section Physical
open AdapterPublicWrapperState AdapterPublicWrapperStorage
open AdapterPublicWrapperRustT (RustT)
open AdapterPublicWrapperRequestMonad
variable {R Error : Type}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [AdapterServerConstructorPrimitive.Standard]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]

/-- The SAME attached physical packet supplies the local owner range internally before any upper/source work. -/
theorem physical_interpreted_upper_owner_handles (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (generator : rand_core.TryCryptoRng R Error) (view : MaterialView source KemSK)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (actual : {result // result ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw
      (n := n) setup generator view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : actual.val.1.ready = some ready)
    (upper : QueryImpl upperSpec (StateT U
      (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (work : OracleComp upperSpec A) (upperBefore : U) (sourceBefore : S)
    (result : ((A × U) × State n source P KemSK) × S)
    (supported : result ∈ support ((simulateQ interpretation
      ((simulateQ (Component.wordQueries cfg rootIndex target)
        ((simulateQ upper work).run upperBefore)).run
          (cold (RegistrationNativeKemServerState.project ready.initial.state, previous)))).run sourceBefore)) :
    OwnerHandles result.1.2.1.1.beacons result.1.2.1.2.1.1.keys.length :=
  interpreted_word_owner_handles cfg rootIndex target interpretation ((simulateQ upper work).run upperBefore) _
    (physical_packet_owner_handles setup generator view previous identityIndex identifier rng actual ready returned)
    sourceBefore result supported
end Physical
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_full_result_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_full_result_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_owner_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_owner_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_owner_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_upper_owner_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_upper_owner_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_upper_terminal_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_upper_terminal_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_interpreted_upper_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_interpreted_upper_owner_handles

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_full_result_support includes [OracleComp.support_simulateQ_run'_subset]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_owner_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_owner_forward, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_full_result_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_owner_handles includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_owner_handles, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_full_result_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_upper_owner_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_owner_forward]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_upper_terminal_owner includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_upper_owner_forward, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_terminal_rank]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_interpreted_upper_owner_handles includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_owner_handles, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_packet_owner_handles]
