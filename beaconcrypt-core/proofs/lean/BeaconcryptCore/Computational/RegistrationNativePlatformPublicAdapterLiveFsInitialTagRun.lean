-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagStack
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelPreparedLog
/-! The same KEM preparation precedes the original initial client and tag-reporting Word service. Projection retains the full returned client and Word states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (TagState)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface (cold)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (Policy)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (lastFixed)
open PqxdhKemIndCca
open PqxdhCorrelatedExpand (RootSpec)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (labels)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog (handler)
open ratchet (RatchetChain)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
  (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (count : Nat) (selected : Fin (count + 1)) (selectedAccept : Nat)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)
variable (refused : Option Nat) (bit : Bool) {Value : Type}
variable (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (native : Native (n := n) (source := source) (P := P))

/-- The actual preparation is followed by the original client, retaining its full tagged result. -/
noncomputable def initialPreparedRun : OracleComp RootSpec
    (Value × (StateGI RootT source KemSK × TagState (n := n) (source := source) (P := P) (KemSK := KemSK))) := do
  let prepared ← PqxdhCorrelatedExpand.rootCoins
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup count selected)
  (simulateQ (initialTaggedStack setup checks ambient selected.val prepared.pairs prepared.publicKey prepared.challenge
    selectedAccept created credential policy refused bit) work).run
      (initialClientGI, (cold native, fun _ => none))

/-- The exact same prepared run with root tags erased, retaining both complete byte states. -/
noncomputable def initialPreparedBytes : OracleComp RootSpec
    (Value × (StateGI RatchetChain source KemSK × WordState (n := n) (source := source) (P := P) (KemSK := KemSK))) := do
  let prepared ← PqxdhCorrelatedExpand.rootCoins
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup count selected)
  (simulateQ (stack (initialG lastFixed refused bit)
    (fun query => simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks ambient selected.val
        prepared.pairs prepared.publicKey prepared.challenge selectedAccept)
      (lower created credential policy query))) work).run (initialClientGI, cold native)

/-- Erasure keeps the actual preparation and all returned byte-state fields. -/
theorem prepared_run_erase :
    Prod.map id (Prod.map (projCI Prod.fst) Prod.fst) <$>
      initialPreparedRun setup checks ambient count selected selectedAccept created credential policy refused bit work native =
      initialPreparedBytes setup checks ambient count selected selectedAccept created credential policy refused bit work native := by
  unfold initialPreparedRun initialPreparedBytes
  rw [map_bind]
  apply bind_congr
  intro prepared
  exact initial_stack_erase setup checks ambient selected.val prepared.pairs prepared.publicKey prepared.challenge
    selectedAccept created credential policy refused bit work initialClientGI (cold native, fun _ => none)

/-- Preparation makes no root-log entry, and the same reached Word state supplies the whole log. -/
theorem prepared_run_tracks :
    (simulateQ handler (initialPreparedRun setup checks ambient count selected selectedAccept created credential policy refused bit work native)).run [] =
      (fun result => (result, labels result.2.2.1.2.2)) <$>
        initialPreparedRun setup checks ambient count selected selectedAccept created credential policy refused bit work native := by
  unfold initialPreparedRun
  rw [simulateQ_bind, StateT.run_bind,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.coins_log, bind_map_left, map_bind]
  apply bind_congr
  intro prepared
  exact initial_stack_tracks setup checks ambient selected.val prepared.pairs prepared.publicKey prepared.challenge
    selectedAccept created credential policy refused bit work initialClientGI (cold native, fun _ => none)

#guard_full_output_values initialPreparedRun includes [PqxdhCorrelatedExpand.rootCoins, initialTaggedStack]
#guard_full_output_values prepared_run_erase includes [initial_stack_erase]
#guard_full_output_values prepared_run_tracks includes [initial_stack_tracks, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.coins_log]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialPreparedRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialPreparedRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialPreparedBytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialPreparedBytes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.prepared_run_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.prepared_run_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.prepared_run_tracks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.prepared_run_tracks
