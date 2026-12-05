-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplitPin
/-! Exact stack reassociation and same-run root chronology for the provenance-tagged source client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_run)
open PqxdhCorrelatedExpand (RootSpec RootOracle rootCoins)
open PqxdhCorrelatedExtractFamily (Message)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (logged uniformRun)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndex (logged_map uniform_map)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (TagState)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (labels)

/-- Reassociate the literal three-layer stack while observing the same outer and Word states. -/
theorem stack3_event {I J K σ τ ρ A : Type} {SA : OracleSpec I} {SB : OracleSpec J} {SC : OracleSpec K}
    (outer : QueryImpl SA (StateT σ (OracleComp SB)))
    (inner : QueryImpl SB (StateT τ (OracleComp SC))) (root : QueryImpl SC (StateT ρ ProbComp))
    (client : OracleComp SA A) (s : σ) (t : τ) (r : ρ) (event : A × (σ × τ) → Bool) :
    event <$> (simulateQ root ((simulateQ (stack outer inner) client).run (s, t))).run' r =
      (fun z => event (z.1, (z.2.1, z.2.2.1))) <$>
        (simulateQ (stack outer (stack inner root)) client).run (s, (t, r)) := by
  simp only [StateT.run'_eq, Functor.map_map]
  calc
    _ = (fun z : ((A × σ) × τ) × ρ => event (z.1.1.1, (z.1.1.2, z.1.2))) <$>
        (simulateQ root ((simulateQ inner ((simulateQ outer client).run s)).run t)).run r := by
      rw [stack_run outer inner client s t, simulateQ_map, StateT.run_map, Functor.map_map]
    _ = _ := by
      rw [stack_run inner root ((simulateQ outer client).run s) t r,
        stack_run outer (stack inner root) client s (t, r), Functor.map_map, Functor.map_map]

section Tagged
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
  (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (count : Nat) (selected : Fin (count + 1)) (selectedAccept : Nat)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source) (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
variable (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
variable {A : Type} (adversary : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) .P) A) (native : Native (n := n) (source := source) (P := P))

/-- The original tagged adversary run once its actual KEM preparation has been sampled. -/
noncomputable def preparedClient (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    OracleComp RootSpec (A × (StateG RootT source KemSK × TagState (n := n) (source := source) (P := P) (KemSK := KemSK))) :=
  (simulateQ (taggedStack setup checks ambient selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept
    created credential policy crypto serverKid bounds refused) adversary).run
    (initialT, (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native, fun _ => none))

/-- The chronological root-query log is exactly the labels in the same final tagged Word trace. -/
theorem logged_taggedRun :
    logged (taggedRun setup checks ambient count selected selectedAccept created credential policy crypto serverKid bounds refused adversary native) =
      (do
        let prepared ← rootCoins (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup count selected)
        (fun z => (z, labels z.2.2.1.2.2)) <$>
          preparedClient setup checks ambient count selected selectedAccept created credential policy crypto serverKid bounds refused adversary native prepared) := by
  unfold logged taggedRun preparedClient
  rw [simulateQ_bind, StateT.run_bind,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.coins_log, bind_map_left]
  apply bind_congr
  intro prepared
  exact stack_tracks setup checks ambient selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept
    created credential policy crypto serverKid bounds refused adversary _

/-- Factor KEM preparation out before the uniform-root part, retaining the exact trace-derived index restriction. -/
theorem uniform_tagged_part {N : Nat} (index : Fin N)
    (out : A × (StateG RootT source KemSK × TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) → Bool × Option Message) :
    restrictIndex index <$> uniformRun (logged (out <$>
      taggedRun setup checks ambient count selected selectedAccept created credential policy crypto serverKid bounds refused adversary native)) =
      (do
        let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup count selected
        (fun z : A × (StateG RootT source KemSK × TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) => restrictIndex index (out z, labels z.2.2.1.2.2)) <$>
          uniformRun (preparedClient setup checks ambient count selected selectedAccept created credential policy crypto serverKid bounds refused adversary native prepared)) := by
  rw [logged_map, uniform_map, Functor.map_map, logged_taggedRun]
  unfold uniformRun
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.coins, bind_map_left,
    simulateQ_map, StateT.run_map, map_bind, Functor.map_map]
  rfl
/-- The actual tagged client and Word service over one pinned fresh root, flattened to the adversary boundary. -/
noncomputable def taggedImplB (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) :
    QueryImpl (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P)
      (StateT (StateG RootT source KemSK × (TagState (n := n) (source := source) (P := P) (KemSK := KemSK) × RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache)) ProbComp) :=
  stack (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG lastOf crypto serverKid bounds refused)
    (stack (wordT setup checks ambient selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept
      created credential policy) (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index root))

/-- Literal cold tagged state and empty cache/counter for the flattened pinned stack. -/
noncomputable def initialTagged : StateG RootT source KemSK ×
    (TagState (n := n) (source := source) (P := P) (KemSK := KemSK) ×
      RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache) :=
  (initialT, ((RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native, fun _ => none), (∅, 0)))

/-- A fresh ordinal is read from the head snapshot's provenance tag and the final Word chronology. -/
noncomputable def indexOf (N : Nat) (point : A × (StateG RootT source KemSK ×
    (TagState (n := n) (source := source) (P := P) (KemSK := KemSK) ×
      RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache))) : Option (Fin N) :=
  (headTag point.2.1).bind fun message =>
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.finIndex N message (labels point.2.2.1.1.2.2)

/-- Per actual KEM preparation, eager pinning has the same index-restricted event distribution on the flattened tagged stack. -/
theorem pinned_prepared_part {N : Nat} (index : Fin N)
    (out : A × (StateG RootT source KemSK × TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) → Bool × Option Message)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    (fun z : A × (StateG RootT source KemSK × TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) => restrictIndex index (out z, labels z.2.2.1.2.2)) <$>
      uniformRun (preparedClient setup checks ambient count selected selectedAccept created credential policy crypto serverKid bounds refused adversary native prepared) =ᵈ
      (do
        let root ← $ᵗ PqxdhSecretInputKdf.RootOutput
        (fun z : A × (StateG RootT source KemSK × (TagState (n := n) (source := source) (P := P) (KemSK := KemSK) × RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache)) => restrictIndex index (out (z.1, (z.2.1, z.2.2.1)), labels z.2.2.1.1.2.2)) <$>
          (simulateQ (taggedImplB setup checks ambient count selected selectedAccept created credential policy crypto serverKid bounds refused prepared index.val root) adversary).run
            (initialTagged native)) := by
  have eager := (uniform_pinned
    (preparedClient setup checks ambient count selected selectedAccept created credential policy crypto serverKid bounds refused adversary native prepared)
      index.val ∅).map (fun z : A × (StateG RootT source KemSK × TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) => restrictIndex index (out z, labels z.2.2.1.2.2))
  have flatten (root : PqxdhSecretInputKdf.RootOutput) :
      (fun z : A × (StateG RootT source KemSK × TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) => restrictIndex index (out z, labels z.2.2.1.2.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index.val root)
          (preparedClient setup checks ambient count selected selectedAccept created credential policy crypto serverKid bounds refused adversary native prepared)).run' (∅, 0) =
      (fun z : A × (StateG RootT source KemSK × (TagState (n := n) (source := source) (P := P) (KemSK := KemSK) × RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache)) => restrictIndex index (out (z.1, (z.2.1, z.2.2.1)), labels z.2.2.1.1.2.2)) <$>
        (simulateQ (taggedImplB setup checks ambient count selected selectedAccept created credential policy crypto serverKid bounds refused prepared index.val root) adversary).run
          (initialTagged native) := by
    exact stack3_event _ _ _ adversary initialT
      (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native, fun _ => none) (∅, 0) _
  simpa only [uniformRun, map_bind, flatten] using eager
end Tagged
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit









/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.stack3_event' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.stack3_event

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.preparedClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.preparedClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.logged_taggedRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.logged_taggedRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.uniform_tagged_part' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.uniform_tagged_part

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.taggedImplB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.taggedImplB

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.initialTagged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.initialTagged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.indexOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.indexOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.pinned_prepared_part' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.pinned_prepared_part

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.logged_taggedRun includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.stack_tracks,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.coins_log]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.uniform_tagged_part includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.logged_taggedRun,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.coins]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.pinned_prepared_part includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.uniform_pinned,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.stack3_event]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.taggedImplB includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.wordT,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl]
