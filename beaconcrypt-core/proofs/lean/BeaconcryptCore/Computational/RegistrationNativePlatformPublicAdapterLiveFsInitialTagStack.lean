-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagNatural
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClientStack
/-! The canonical initial client uses the accepted tag-reporting Word service. Erasure retains complete client and Word states, and actual reads keep the captured dispatch and original root/snapshot tables. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (TagState)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply stack_run)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (Policy)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (lastFixed)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret)
open PqxdhKemIndCca
open PqxdhCorrelatedExpand (RootSpec)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (labels)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog (handler)
open ratchet (RatchetChain)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
  (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
variable (challenge : MlKem768Ciphertext) (selectedAccept : Nat)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)
local notation "TS" => TagState (n := n) (source := source) (P := P) (KemSK := KemSK)
local notation "W" => wordT setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy
local notation "service" => RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks ambient selected pairs publicKey challenge selectedAccept

/-- Initial queries run on the unchanged actual tag-reporting Word implementation. -/
noncomputable def initialTaggedStack (refused : Option Nat) (bit : Bool) :
    QueryImpl Combined (StateT (StateGI RootT source KemSK × TS) (OracleComp RootSpec)) :=
  stack (initialG lastOf refused bit) W

/-- Forgetting only root tags and the private tag table gives the same complete byte stack. -/
theorem initial_stack_erase (refused : Option Nat) (bit : Bool) {Value : Type}
    (work : OracleComp Combined Value) (before : StateGI RootT source KemSK) (privateState : TS) :
    Prod.map id (Prod.map (projCI Prod.fst) Prod.fst) <$>
      (simulateQ (initialTaggedStack setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy refused bit) work).run (before, privateState) =
      (simulateQ (stack (initialG lastFixed refused bit)
        (fun query => simulateQ service (lower created credential policy query))) work).run
        (projCI Prod.fst before, privateState.1) := by
  exact stack_realize _ _ tauT (projCI Prod.fst)
    (fun query state => initial_realize Prod.fst Prod.fst lastOf lastOf_compat refused bit query state)
    _ _ Prod.fst
    (word_erase setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy)
    work before privateState

/-- An actual interpreted initial read preserves dispatch, roots and snapshots through its full returned state. -/
theorem initial_stack_read_fields (refused : Option Nat) (bit : Bool) (request : Request)
    (before : StateGI RootT source KemSK) (privateState : TS)
    (result : Option (Secret source KemSK) × (StateGI RootT source KemSK × TS))
    (supported : result ∈ support ((initialTaggedStack setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy refused bit (.inr request)).run (before, privateState))) :
    result.2.1.selected = before.selected ∧ result.2.1.core.roots = before.core.roots ∧
      result.2.1.core.snapshots = before.core.snapshots := by
  rw [initialTaggedStack, stack_apply, support_map] at supported
  obtain ⟨actual, wordRun, rfl⟩ := supported
  have raw : actual.1 ∈ support ((initialG (ObsT := ObsT) lastOf refused bit (.inr request)).run before) := by
    apply support_simulateQ_run'_subset W _ privateState
    rw [StateT.run'_eq, support_map]
    exact ⟨actual, wordRun, rfl⟩
  obtain ⟨returned, readRun, final⟩ := mem_support_bind_peel _ _ raw
  have same := eq_of_mem_support_pure _ final
  have fields := readT_fields _ refused request before.core returned readRun
  change actual.1.2.selected = before.selected ∧ actual.1.2.core.roots = before.core.roots ∧
    actual.1.2.core.snapshots = before.core.snapshots
  rw [same]
  exact ⟨rfl, fields.2.1, fields.2.2⟩

/-- The same actual initial run has exactly its reached Word trace as its private root-query log. -/
theorem initial_stack_tracks (refused : Option Nat) (bit : Bool) {Value : Type}
    (work : OracleComp Combined Value) (before : StateGI RootT source KemSK) (privateState : TS) :
    (simulateQ handler ((simulateQ
      (initialTaggedStack setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy refused bit)
      work).run (before, privateState))).run (labels privateState.1.2.2) =
      (fun result => (result, labels result.2.2.1.2.2)) <$>
        (simulateQ (initialTaggedStack setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy refused bit)
          work).run (before, privateState) := by
  have tracked := program_tracks W (fun state : TS => labels state.1.2.2)
    (word_tracks setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy)
    ((simulateQ (initialG lastOf refused bit) work).run before) privateState
  have mapped := map_tracks
    (fun result : (Value × StateGI RootT source KemSK) × TS => (result.1.1, (result.1.2, result.2)))
    (fun state : TS => labels state.1.2.2)
    (fun state : StateGI RootT source KemSK × TS => labels state.2.1.2.2)
    (fun _ => rfl) _ _ tracked
  have fold :
      (fun result : (Value × StateGI RootT source KemSK) × TS => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ W ((simulateQ (initialG lastOf refused bit) work).run before)).run privateState =
        (simulateQ (initialTaggedStack setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy refused bit) work).run (before, privateState) := by
    simpa only [initialTaggedStack, Functor.map_map, Prod.eta, id_map'] using congrArg
      (Functor.map (fun result : (Value × StateGI RootT source KemSK) × TS => (result.1.1, (result.1.2, result.2))))
      (stack_run (initialG lastOf refused bit) W work before privateState)
  simpa only [fold] using mapped

#guard_full_output_values initialTaggedStack includes [initialG, wordT]
#guard_full_output_values initial_stack_erase includes [stack_realize, initial_realize, word_erase]
#guard_full_output_values initial_stack_read_fields includes [readT_fields]
#guard_full_output_values initial_stack_tracks includes [program_tracks, word_tracks]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialTaggedStack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialTaggedStack

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_stack_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_stack_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_stack_read_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_stack_read_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_stack_tracks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_stack_tracks
