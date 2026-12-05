-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverLog
/-! Original preparation and uniform interpretation retain the same captured root-log membership. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open PqxdhCorrelatedExpand (RootSpec)
open PqxdhCorrelatedExtractFamily (Message)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT ObsT)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (TagState)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (labels)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsInitialTag
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
  (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (count : Nat) (selected : Fin (count + 1)) (selectedAccept : Nat)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
variable (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
local notation "GI" => StateGI RootT source KemSK
local notation "TS" => TagState (n := n) (source := source) (P := P) (KemSK := KemSK)
local notation "InitSpec" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)

/-- The actual stacked initial client retains captured membership with its complete returned states. -/
theorem initial_stack_dispatch_logged (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (refused : Option Nat) (bit : Bool) {Value : Type}
    (work : OracleComp InitSpec Value) (native : Native (n := n) (source := source) (P := P))
    (actual : Value × (GI × TS))
    (called : actual ∈ support ((simulateQ (initialTaggedStack setup checks ambient selected.val pairs publicKey challenge
      selectedAccept created credential policy refused bit) work).run
        (initialClientGI, (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native, fun _ => none)))) :
    ∀ message, dispatchTag actual.2.1 = some message → message ∈ labels actual.2.2.1.2.2 := by
  have nested : ((actual.1, actual.2.1), actual.2.2) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.wordT setup checks ambient
        selected.val pairs publicKey challenge selectedAccept created credential policy)
        ((simulateQ (initialG RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastOf refused bit) work).run initialClientGI)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native, fun _ => none)) := by
    rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run, support_map]
    exact ⟨actual, called, rfl⟩
  exact initial_cold_dispatch_logged setup checks ambient selected.val pairs publicKey challenge selectedAccept
    created credential policy refused bit work native _ nested

/-- The SAME actual original preparation supplies the retained initial client and tag-table priors. -/
theorem initial_prepared_dispatch_logged (refused : Option Nat) (bit : Bool) {Value : Type}
    (work : OracleComp InitSpec Value) (native : Native (n := n) (source := source) (P := P))
    (actual : Value × (GI × TS))
    (called : actual ∈ support (initialPreparedRun setup checks ambient count selected selectedAccept
      created credential policy refused bit work native)) :
    ∀ message, dispatchTag actual.2.1 = some message → message ∈ labels actual.2.2.1.2.2 := by
  simp only [initialPreparedRun] at called
  obtain ⟨prepared, _, called⟩ := mem_support_bind_peel _ _ called
  exact initial_stack_dispatch_logged setup checks ambient count selected selectedAccept created credential policy
    prepared.pairs prepared.publicKey prepared.challenge refused bit work native actual called

open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (logged uniformRun)

/-- The original preparation's actual full result supplies membership in that SAME root log. -/
theorem initial_prepared_root_log_member (refused : Option Nat) (bit : Bool) {Value : Type}
    (work : OracleComp InitSpec Value) (native : Native (n := n) (source := source) (P := P))
    (actual : (Value × (GI × TS)) × List Message)
    (called : actual ∈ support (logged (initialPreparedRun setup checks ambient count selected selectedAccept
      created credential policy refused bit work native))) :
    ∀ message, dispatchTag actual.1.2.1 = some message → message ∈ actual.2 := by
  rw [logged, prepared_run_tracks] at called
  obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ called
  exact initial_prepared_dispatch_logged setup checks ambient count selected selectedAccept created credential policy
    refused bit work native point supported

/-- Original stateful uniform interpretation retains membership for the SAME mapped decision and tag. -/
theorem initial_uniform_root_log_member (refused : Option Nat) (bit : Bool) {Value : Type}
    (work : OracleComp InitSpec Value) (native : Native (n := n) (source := source) (P := P))
    (decision : Value × (GI × TS) → Bool) (actual : (Bool × Option Message) × List Message)
    (called : actual ∈ support (uniformRun (logged
      ((fun point => (decision point, dispatchTag point.2.1)) <$>
        initialPreparedRun setup checks ambient count selected selectedAccept created credential policy refused bit work native)))) :
    ∀ message, actual.1.2 = some message → message ∈ actual.2 := by
  have free : actual ∈ support (logged
      ((fun point => (decision point, dispatchTag point.2.1)) <$>
        initialPreparedRun setup checks ambient count selected selectedAccept created credential policy refused bit work native)) :=
    OracleComp.support_simulateQ_run'_subset PqxdhCorrelatedExpandHybrid.uniformImpl _ ∅ called
  simp only [logged, simulateQ_map, StateT.run_map] at free
  obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ free
  exact initial_prepared_root_log_member setup checks ambient count selected selectedAccept created credential policy
    refused bit work native point supported


#guard_full_output_values initial_stack_dispatch_logged includes [initial_cold_dispatch_logged]
#guard_full_output_values initial_prepared_dispatch_logged includes [initial_stack_dispatch_logged]
#guard_full_output_values initial_prepared_root_log_member includes [initial_prepared_dispatch_logged, RegistrationNativePlatformPublicAdapterLiveFsInitialTag.prepared_run_tracks]
#guard_full_output_values initial_uniform_root_log_member includes [initial_prepared_root_log_member, OracleComp.support_simulateQ_run'_subset]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_stack_dispatch_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_stack_dispatch_logged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_prepared_dispatch_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_prepared_dispatch_logged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_prepared_root_log_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_prepared_root_log_member

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_uniform_root_log_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_uniform_root_log_member
