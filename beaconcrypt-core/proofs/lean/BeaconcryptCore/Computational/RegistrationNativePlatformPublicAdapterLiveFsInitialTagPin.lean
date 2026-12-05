-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplitStack
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplitPin
/-! Pinning the same prepared initial client retains its complete state and captured-dispatch output. The preparation precedes the eager root sample and the actual three-level tagged stack. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT wordT lastOf)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (TagState)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
open RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs (RootCache pinImpl)
open RegistrationNativePlatformPublicAdapterLiveFsRootSplit (restrictIndex uniform_pinned stack3_event)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (uniformRun)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (labels)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface (cold)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (Policy)
open PqxdhKemIndCca
open PqxdhCorrelatedExpand (RootSpec RootOracle)
open PqxdhSecretInputKdf (RootOutput)
open PqxdhCorrelatedExtractFamily (Message)
variable {n : Nat} {I KemSK P E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
  (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (selectedAccept : Nat)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)
variable (refused : Option Nat) (bit : Bool) {Value : Type}
variable (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (native : Native (n := n) (source := source) (P := P))
local notation "TS" => TagState (n := n) (source := source) (P := P) (KemSK := KemSK)
local notation "Joint" => Value × (StateGI RootT source KemSK × TS)

/-- One actual prepared sample fixes the same unchanged initial tagged client. -/
noncomputable def preparedInitialClient
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) : OracleComp RootSpec Joint :=
  (simulateQ (initialTaggedStack setup checks ambient selected prepared.pairs prepared.publicKey prepared.challenge
    selectedAccept created credential policy refused bit) work).run (initialClientGI, (cold native, fun _ => none))

/-- The actual initial client and Word service are stacked over the original pin implementation. -/
noncomputable def initialPinnedStack
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) (index : Nat) (root : RootOutput) :
    QueryImpl (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK))
      (StateT (StateGI RootT source KemSK × (TS × RootCache)) ProbComp) :=
  stack (initialG lastOf refused bit)
    (stack (wordT setup checks ambient selected prepared.pairs prepared.publicKey prepared.challenge selectedAccept
      created credential policy) (pinImpl index root))

/-- One fixed preparation pins the exact output and its actual reached Word log, with complete client state retained. -/
theorem prepared_initial_pin {N : Nat} (index : Fin N) (out : Joint → Bool × Option Message)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    (fun result : Joint => restrictIndex index (out result, labels result.2.2.1.2.2)) <$>
      uniformRun (preparedInitialClient setup checks ambient selected selectedAccept created credential policy refused bit work native prepared) =ᵈ
      (do
        let root ← $ᵗ RootOutput
        (fun result : Value × (StateGI RootT source KemSK × (TS × RootCache)) =>
          restrictIndex index (out (result.1, (result.2.1, result.2.2.1)), labels result.2.2.1.1.2.2)) <$>
          (simulateQ (initialPinnedStack setup checks ambient selected selectedAccept created credential policy refused bit prepared index.val root) work).run
            (initialClientGI, ((cold native, fun _ => none), (∅, 0)))) := by
  let event : Joint → Bool := fun result => restrictIndex index (out result, labels result.2.2.1.2.2)
  have mapped := (uniform_pinned
    (preparedInitialClient setup checks ambient selected selectedAccept created credential policy refused bit work native prepared)
    index.val ∅).map event
  have rearrange :
      event <$> (do
        let root ← $ᵗ RootOutput
        (simulateQ (pinImpl index.val root)
          (preparedInitialClient setup checks ambient selected selectedAccept created credential policy refused bit work native prepared)).run' (∅, 0)) =
      (do
        let root ← $ᵗ RootOutput
        (fun result : Value × (StateGI RootT source KemSK × (TS × RootCache)) =>
          restrictIndex index (out (result.1, (result.2.1, result.2.2.1)), labels result.2.2.1.1.2.2)) <$>
          (simulateQ (initialPinnedStack setup checks ambient selected selectedAccept created credential policy refused bit prepared index.val root) work).run
            (initialClientGI, ((cold native, fun _ => none), (∅, 0)))) := by
    rw [map_bind]
    apply bind_congr
    intro root
    exact stack3_event (initialG lastOf refused bit)
      (wordT setup checks ambient selected prepared.pairs prepared.publicKey prepared.challenge selectedAccept created credential policy)
      (pinImpl index.val root) work initialClientGI (cold native, fun _ => none) (∅, 0) event
  rw [← rearrange]
  exact mapped

/-- An output map retains the same complete prepared run and its exact actual root-query log. -/
theorem initial_prepared_log (count : Nat) (chosen : Fin (count + 1))
    (out : Joint → Bool × Option Message) :
    (simulateQ RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.handler
      (out <$> initialPreparedRun setup checks ambient count chosen selectedAccept created credential policy refused bit work native)).run [] =
      (fun result : Joint => (out result, labels result.2.2.1.2.2)) <$>
        initialPreparedRun setup checks ambient count chosen selectedAccept created credential policy refused bit work native := by
  rw [simulateQ_map, StateT.run_map, prepared_run_tracks, Functor.map_map]

open Classical in
/-- Index restriction reads the exact actual prepared trace of the same full client, without a tag-membership premise. -/
theorem initial_prepared_index {N : Nat} (index : Fin N) (count : Nat) (chosen : Fin (count + 1))
    (out : Joint → Bool × Option Message) :
    (fun result => result.1 && decide (result.2 = some index)) <$>
      uniformRun (RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.indexedClient N
        (out <$> initialPreparedRun setup checks ambient count chosen selectedAccept created credential policy refused bit work native)) =
      (fun result : Joint => restrictIndex index (out result, labels result.2.2.1.2.2)) <$>
        uniformRun (initialPreparedRun setup checks ambient count chosen selectedAccept created credential policy refused bit work native) := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.indexedClient
  rw [RegistrationNativePlatformPublicAdapterLiveFsRootIndex.uniform_map, Functor.map_map]
  change restrictIndex index <$> uniformRun (RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.logged
    (out <$> initialPreparedRun setup checks ambient count chosen selectedAccept created credential policy refused bit work native)) = _
  rw [← RegistrationNativePlatformPublicAdapterLiveFsRootIndex.uniform_map]
  unfold RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.logged
  rw [initial_prepared_log]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootIndex.uniform_map, Functor.map_map]

/-- Interpreting original preparation coins retains the entire incoming root cache. -/
theorem uniform_rootCoins {A : Type} (coins : ProbComp A) (cache : RootOracle.QueryCache) :
    (simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl (PqxdhCorrelatedExpand.rootCoins coins)).run cache =
      (fun value => (value, cache)) <$> coins := by
  unfold PqxdhCorrelatedExpand.rootCoins PqxdhCorrelatedExpandHybrid.uniformImpl
  rw [QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget,
    simulateQ_ofLift_eq_self]
  change (coins >>= fun value => pure (value, cache)) = _
  rw [map_eq_bind_pure_comp]
  rfl

/-- Actual preparation runs first and leaves the root cache empty for the same client. -/
theorem uniform_prepared (count : Nat) (chosen : Fin (count + 1)) :
    uniformRun (initialPreparedRun setup checks ambient count chosen selectedAccept created credential policy refused bit work native) =
      (do
        let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup count chosen
        uniformRun (preparedInitialClient setup checks ambient chosen.val selectedAccept created credential policy refused bit work native prepared)) := by
  unfold initialPreparedRun uniformRun
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, uniform_rootCoins, bind_map_left, map_bind]
  rfl

/-- The actual preparation remains before the eager pin sample in the restricted experiment. -/
theorem initial_prepared_pin {N : Nat} (index : Fin N) (count : Nat) (chosen : Fin (count + 1))
    (out : Joint → Bool × Option Message) :
    (fun result => result.1 && decide (result.2 = some index)) <$>
      uniformRun (RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.indexedClient N
        (out <$> initialPreparedRun setup checks ambient count chosen selectedAccept created credential policy refused bit work native)) =ᵈ
      (do
        let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup count chosen
        let root ← $ᵗ RootOutput
        (fun result : Value × (StateGI RootT source KemSK × (TS × RootCache)) =>
          restrictIndex index (out (result.1, (result.2.1, result.2.2.1)), labels result.2.2.1.1.2.2)) <$>
          (simulateQ (initialPinnedStack setup checks ambient chosen.val selectedAccept created credential policy refused bit prepared index.val root) work).run
            (initialClientGI, ((cold native, fun _ => none), (∅, 0)))) := by
  rw [initial_prepared_index, uniform_prepared, map_bind]
  apply EvalDistEq.bind_right
  intro prepared
  exact prepared_initial_pin setup checks ambient chosen.val selectedAccept created credential policy refused bit work native index out prepared

#guard_full_output_values preparedInitialClient includes [initialTaggedStack]
#guard_full_output_values initialPinnedStack includes [stack, pinImpl]
#guard_full_output_values prepared_initial_pin includes [uniform_pinned, stack3_event]
#guard_full_output_values initial_prepared_log includes [prepared_run_tracks]
#guard_full_output_values initial_prepared_index includes [initial_prepared_log]
#guard_full_output_values uniform_prepared includes [uniform_rootCoins]
#guard_full_output_values initial_prepared_pin includes [prepared_initial_pin, uniform_prepared]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.prepared_initial_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.prepared_initial_pin
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_prepared_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_prepared_log
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_prepared_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_prepared_index
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.uniform_rootCoins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.uniform_rootCoins
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.uniform_prepared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.uniform_prepared
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_prepared_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_prepared_pin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.preparedInitialClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.preparedInitialClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialPinnedStack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialPinnedStack
