-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
import BeaconcryptCore.Computational.RawCtxPublishedLineage
import BeaconcryptCore.Computational.RawCtxSourceLineagePositions
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels
/-! The source byte gate and production lineage checker use the same finite values. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate
open PqxdhJointKdfGame RawCtxSourceChainHandles RawCtxSourceLineagePositions RawCtxLiveLineage
variable {Atom : Type}

/-- The execution's production-view step is the actual source next-chain and material derivation. -/
theorem step_source (source : FixedHkdfSha512NoSaltSource) (roots : Atom → RatchetChain) (origin : Chain Atom) :
    RawCtxPublishedLineage.step (PqxdhJointKdf.productionStream source.crypto) (chainOf source roots origin) =
      (chainOf source roots (.next origin), materialOf source roots origin) := by
  unfold RawCtxPublishedLineage.step RawCtxFunctionalFamily.execute
  rw [RawCtxKdfRequestTable.fullResponse_source]
  exact source_step source roots origin

/-- Iterating the same source transition from the next handle shifts its position by one. -/
theorem shift (origin : Chain Atom) (position : Nat) :
    inputAt (.next origin) position = inputAt origin (position + 1) := by
  induction position with
  | zero => rfl
  | succ position ih => simp only [inputAt, ih]
/-- The private production walk and original blocked list contain the same byte values. -/
theorem walk_membership (source : FixedHkdfSha512NoSaltSource) (roots : Atom → RatchetChain)
    (origin : Chain Atom) (position : Nat) (value : RatchetChain) :
    value ∈ RawCtxPublishedLineage.lineage (PqxdhJointKdf.productionStream source.crypto) (chainOf source roots origin) position ++
      (RawCtxLiveLineage.lineage origin).map (chainOf source roots) ↔
    value ∈ forbidden source roots (inputAt origin position) := by
  induction position generalizing origin value with
  | zero =>
    have origin_mem : chainOf source roots origin ∈ (RawCtxLiveLineage.lineage origin).map (chainOf source roots) :=
      List.mem_map.mpr ⟨origin, RawCtxLiveLineage.self_mem origin, rfl⟩
    simp only [RawCtxPublishedLineage.lineage, RawCtxFiniteLineageCheck.trace, inputAt, forbidden,
      RawCtxLiveLineage.lineage, List.map_cons, List.mem_append, List.mem_cons]
    have step := step_source source roots origin
    simp only [step, RawCtxFiniteLineageCheck.nativeKey, materialOf, chainOf]
    simp only [List.mem_map] at origin_mem
    aesop
  | succ position ih =>
    have origin_mem : chainOf source roots origin ∈ (RawCtxLiveLineage.lineage origin).map (chainOf source roots) :=
      List.mem_map.mpr ⟨origin, RawCtxLiveLineage.self_mem origin, rfl⟩
    rw [← shift origin position]
    have head : chainOf source roots (.next origin) ∈ RawCtxPublishedLineage.lineage
        (PqxdhJointKdf.productionStream source.crypto) (chainOf source roots (.next origin)) position := by
      cases position <;> simp [RawCtxPublishedLineage.lineage, RawCtxFiniteLineageCheck.trace]
    have origin_in : chainOf source roots origin ∈ forbidden source roots (inputAt (.next origin) position) := by
      apply (ih (.next origin) (chainOf source roots origin)).mp
      apply List.mem_append.mpr
      right
      exact List.mem_map.mpr ⟨origin, List.mem_cons_of_mem _ (RawCtxLiveLineage.self_mem origin), rfl⟩
    have next := ih (.next origin) value
    simp only [RawCtxPublishedLineage.lineage, RawCtxFiniteLineageCheck.trace, step_source,
      RawCtxLiveLineage.lineage, List.map_cons, List.mem_append, List.mem_cons] at next ⊢
    simp only [RawCtxPublishedLineage.lineage] at head
    simp only [List.mem_map] at origin_mem
    aesop

/-- The private gate follows the reached full-response view, while retaining the exact original initial ancestors. -/
noncomputable def journalBlockedWith (source : FixedHkdfSha512NoSaltSource)
    (prior : RawCtxSelectedParentTable.Prior)
    (kind : RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.Kind) (root : RatchetChain) (position : Nat) : List RatchetChain :=
  let origin := RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.sendOriginOf kind root
  (RawCtxPublishedLineage.lineage prior (chainOf source id origin) position ++
    (RawCtxLiveLineage.lineage origin).map (chainOf source id)) ++
      [chainOf source id (.initialFirst (.root root)), chainOf source id (.initialSecond (.root root))]

/-- Every reached earlier chain appears in the same private full-response walk. -/
theorem walk_ancestor (source : FixedHkdfSha512NoSaltSource) (prior : RawCtxSelectedParentTable.Prior)
    (root : RatchetChain) (earlier position : Nat) (bounded : earlier ≤ position) :
    Ratchet.chainAt (withInterpreter (RawCtxPositionedOwner.crypto source.crypto) (RawCtxFunctionalFamily.execute prior)) root earlier ∈
      RawCtxPublishedLineage.lineage prior root position := by
  induction position generalizing root earlier with
  | zero =>
    have zero : earlier = 0 := Nat.le_zero.mp bounded
    subst earlier
    simp [RawCtxPublishedLineage.lineage, RawCtxFiniteLineageCheck.trace, Ratchet.chainAt]
  | succ position ih =>
    cases earlier with
    | zero => simp [RawCtxPublishedLineage.lineage, RawCtxFiniteLineageCheck.trace, Ratchet.chainAt]
    | succ earlier =>
      have smaller : earlier ≤ position := Nat.le_of_succ_le_succ bounded
      simp only [RawCtxPublishedLineage.lineage, RawCtxFiniteLineageCheck.trace, List.mem_cons]
      right
      have next := ih (RawCtxPublishedLineage.step prior root).1 earlier smaller
      rw [RawCtxPublishedLineage.step_model (RawCtxPositionedOwner.crypto source.crypto) prior root] at next ⊢
      simpa only [RawCtxPublishedLineage.lineage, Ratchet.chainAt, Function.iterate_succ_apply] using next

/-- The journal-based byte gate retains every earlier reached chain without requiring distinct inputs or outputs. -/
theorem journal_ancestor (source : FixedHkdfSha512NoSaltSource) (prior : RawCtxSelectedParentTable.Prior)
    (kind : RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.Kind) (root : RatchetChain)
    (earlier position : Nat) (bounded : earlier ≤ position) :
    Ratchet.chainAt (withInterpreter (RawCtxPositionedOwner.crypto source.crypto) (RawCtxFunctionalFamily.execute prior))
      (chainOf source id (RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.sendOriginOf kind root)) earlier ∈
      journalBlockedWith source prior kind root position := by
  unfold journalBlockedWith
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  left
  exact walk_ancestor source prior _ earlier position bounded

/-- The reached journal's actual target material key is always included in that same byte gate. -/
theorem journal_target (source : FixedHkdfSha512NoSaltSource) (prior : RawCtxSelectedParentTable.Prior)
    (kind : RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.Kind) (root : RatchetChain) (position : Nat) :
    RawCtxFiniteLineageCheck.nativeKey (Ratchet.msgKeyAt
      (withInterpreter (RawCtxPositionedOwner.crypto source.crypto) (RawCtxFunctionalFamily.execute prior))
      (chainOf source id (RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.sendOriginOf kind root)) position) ∈
      journalBlockedWith source prior kind root position := by
  unfold journalBlockedWith
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  left
  exact RawCtxPublishedLineage.material_mem (RawCtxPositionedOwner.crypto source.crypto) prior _ position

/-- An actual retained callback walk is the exact initial segment of the same private byte gate. -/
theorem journal_walk (source : FixedHkdfSha512NoSaltSource) (fallback : RawCtxSelectedParentTable.Prior)
    (before after : RawCtxKdfRequestTable.Table) (extension : RawCtxCursorLineage.Extends before after)
    (kind : RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.Kind) (root : RatchetChain)
    (depth remaining : Nat) (result : List PqxdhSecretInputKdf.RootOutput × PqxdhSecretInputKdf.RootOutput)
    (walked : RawCtxCursorLineage.walk before depth
      (RawCtxSelectedQueryTrace.rootVector (chainOf source id (RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.sendOriginOf kind root))) = some result) :
    journalBlockedWith source (RawCtxSelectedParentTable.view fallback after) kind root (depth + remaining) =
      ((result.1.map RawCtxFreshChainCut.concreteChain ++ RawCtxPublishedLineage.lineage (RawCtxSelectedParentTable.view fallback after)
          (RawCtxFreshChainCut.concreteChain result.2) remaining) ++
        (RawCtxLiveLineage.lineage (RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.sendOriginOf kind root)).map (chainOf source id)) ++
        [chainOf source id (.initialFirst (.root root)), chainOf source id (.initialSecond (.root root))] := by
  unfold journalBlockedWith
  have walk := RawCtxPublishedLineage.retained_lineage fallback before after extension depth remaining
    (RawCtxSelectedQueryTrace.rootVector (chainOf source id (RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.sendOriginOf kind root))) result walked
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.concrete_rootVector] at walk
  dsimp only
  rw [walk]

/-- Every input actually recorded in the retained walk is blocked by the same private byte gate. -/
theorem journal_walk_member (source : FixedHkdfSha512NoSaltSource) (fallback : RawCtxSelectedParentTable.Prior)
    (before after : RawCtxKdfRequestTable.Table) (extension : RawCtxCursorLineage.Extends before after)
    (kind : RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.Kind) (root : RatchetChain)
    (depth remaining : Nat) (result : List PqxdhSecretInputKdf.RootOutput × PqxdhSecretInputKdf.RootOutput)
    (walked : RawCtxCursorLineage.walk before depth
      (RawCtxSelectedQueryTrace.rootVector (chainOf source id (RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.sendOriginOf kind root))) = some result)
    (input : PqxdhSecretInputKdf.RootOutput) (present : input ∈ result.1) :
    RawCtxFreshChainCut.concreteChain input ∈ journalBlockedWith source (RawCtxSelectedParentTable.view fallback after) kind root (depth + remaining) := by
  rw [journal_walk source fallback before after extension kind root depth remaining result walked]
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  left
  exact List.mem_map.mpr ⟨input, present, rfl⟩

/-- The production walk retains the exact initial ancestors and both original initial-half exclusions. -/
noncomputable def journalBlocked (source : FixedHkdfSha512NoSaltSource)
    (kind : RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.Kind) (root : RatchetChain) (position : Nat) : List RatchetChain :=
  let origin := RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.sendOriginOf kind root
  (RawCtxPublishedLineage.lineage (PqxdhJointKdf.productionStream source.crypto) (chainOf source id origin) position ++
    (RawCtxLiveLineage.lineage origin).map (chainOf source id)) ++
      [chainOf source id (.initialFirst (.root root)), chainOf source id (.initialSecond (.root root))]

/-- No distinctness or output inequality is needed for equality of the source byte sets. -/
theorem blocked_membership (source : FixedHkdfSha512NoSaltSource)
    (kind : RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.Kind) (root : RatchetChain) (position : Nat) (value : RatchetChain) :
    value ∈ journalBlocked source kind root position ↔
      value ∈ RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blockedOf source kind root position := by
  unfold journalBlocked RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blockedOf
  simp only [List.mem_append]
  have h := walk_membership source id (RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.sendOriginOf kind root) position value
  simp only [List.mem_append] at h
  exact or_congr h Iff.rfl

/-- The original disclosure byte gate is unchanged when evaluated by the production lineage walk. -/
theorem record_fresh (source : FixedHkdfSha512NoSaltSource)
    (kind : RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.Kind) (root : RatchetChain) (position : Nat)
    (prior : List RatchetChain) {mlSource : RegistrationNativeMldsa.Source} {KemSK : Type}
    (history : RegistrationNativePlatformPublicAdapterLiveDisclosure.History mlSource KemSK) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.RecordFresh (journalBlocked source kind root position) prior history ↔
      RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.RecordFresh
        (RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blockedOf source kind root position) prior history := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.RecordFresh RawCtxLiveLineage.FreshValues
  constructor <;> intro fresh value member
  · exact fresh value ((blocked_membership source kind root position value).mpr member)
  · exact fresh value ((blocked_membership source kind root position value).mp member)

/-- At the real source endpoint, the retained-view gate is exactly the production walk gate. -/
theorem journal_production (source : FixedHkdfSha512NoSaltSource)
    (kind : RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.Kind) (root : RatchetChain) (position : Nat) :
    journalBlockedWith source (PqxdhJointKdf.productionStream source.crypto) kind root position = journalBlocked source kind root position := rfl

/-- At the production endpoint the original byte-freshness predicate is exactly the journal predicate. -/
theorem record_fresh_journal (source : FixedHkdfSha512NoSaltSource)
    (kind : RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.Kind) (root : RatchetChain) (position : Nat)
    (prior : List RatchetChain) {mlSource : RegistrationNativeMldsa.Source} {KemSK : Type}
    (history : RegistrationNativePlatformPublicAdapterLiveDisclosure.History mlSource KemSK) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.RecordFresh
      (journalBlockedWith source (PqxdhJointKdf.productionStream source.crypto) kind root position) prior history ↔
      RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.RecordFresh
        (RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blockedOf source kind root position) prior history := by
  rw [journal_production]
  exact record_fresh source kind root position prior history

#guard_full_output_values record_fresh_journal includes [journal_production, record_fresh]
open Classical in
/-- The executable Boolean byte-gate decision itself is identical at the original source endpoint. -/
theorem record_fresh_decision (source : FixedHkdfSha512NoSaltSource)
    (kind : RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.Kind) (root : RatchetChain) (position : Nat)
    (prior : List RatchetChain) {mlSource : RegistrationNativeMldsa.Source} {KemSK : Type}
    (history : RegistrationNativePlatformPublicAdapterLiveDisclosure.History mlSource KemSK) :
    (decide (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.RecordFresh
      (journalBlockedWith source (PqxdhJointKdf.productionStream source.crypto) kind root position) prior history) : Bool) =
    decide (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.RecordFresh
      (RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blockedOf source kind root position) prior history) := by
  exact propext (record_fresh_journal source kind root position prior history) ▸ rfl

#guard_full_output_values record_fresh_decision includes [record_fresh_journal]
#guard_full_output_values journal_walk_member includes [journal_walk]
#guard_full_output_values journal_ancestor includes [walk_ancestor]
#guard_full_output_values walk_ancestor includes [RawCtxPublishedLineage.step_model]
#guard_full_output_values journal_walk includes [RawCtxPublishedLineage.retained_lineage, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.concrete_rootVector]
#guard_full_output_values journal_target includes [RawCtxPublishedLineage.material_mem]
#guard_full_output_values step_source includes [RawCtxKdfRequestTable.fullResponse_source, RawCtxSourceChainHandles.source_step]
#guard_full_output_values walk_membership includes [step_source, shift, RawCtxLiveLineage.self_mem]
#guard_full_output_values blocked_membership includes [walk_membership]
#guard_full_output_values record_fresh includes [blocked_membership]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.step_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.step_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.shift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.shift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.walk_membership' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.walk_membership

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.journalBlocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.journalBlocked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.blocked_membership' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.blocked_membership

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.record_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.record_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.journalBlockedWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.journalBlockedWith

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.journal_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.journal_target

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.journal_production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.journal_production

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.record_fresh_journal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.record_fresh_journal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.journal_walk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.journal_walk

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.record_fresh_decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.record_fresh_decision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.walk_ancestor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.walk_ancestor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.journal_ancestor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.journal_ancestor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.journal_walk_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate.journal_walk_member
