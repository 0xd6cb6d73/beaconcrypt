-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellServiceCore

/-! The final target-key test as a same-world cell probe.

The analysed client performs its unchanged work and then requests the material at its public target coordinate, if any. The service answers that final step purely from the current world. The observer tests the returned key against the original candidates, retaining the key exclusion together with the original root and lineage exclusions. The probe adds no query after source interpretation. -/

open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService

open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (cellAt)

/-- The target cell's message key in this world. -/
noncomputable def keyAt (source : FixedHkdfSha512NoSaltSource) (world : World)
    (q : Direction × Nat) : RootOutput :=
  (material (cellAt source (world.start q.1) (world.cells q.1) q.2)).1

/-- The final target key is absent from the candidate list; an absent target imposes no extra test. -/
noncomputable def keyFree {Result : Type} (source : FixedHkdfSha512NoSaltSource) (world : World)
    (tpos : Result → Option (Direction × Nat)) (cands : Result → List RootOutput) (r : Result) : Bool :=
  match tpos r with
  | none => true
  | some q => !decide (keyAt source world q ∈ cands r)

/-- The original root and lineage event together with the required target-key exclusion. -/
noncomputable def eventK {Result : Type} (source : FixedHkdfSha512NoSaltSource) (world : World)
    (ok : Result → Bool) (span : Direction → Result → Nat) (cands : Result → List RootOutput)
    (tpos : Result → Option (Direction × Nat)) (r : Result) : Bool :=
  event source world ok span cands r && keyFree source world tpos cands r

/-- The final target material is evaluated in the same world as the client run. -/
noncomputable def targetMaterial {Result : Type} (source : FixedHkdfSha512NoSaltSource) (world : World)
    (tpos : Result → Option (Direction × Nat)) (r : Result) : Option Material :=
  (tpos r).map fun q => material (cellAt source (world.start q.1) (world.cells q.1) q.2)

section Probe
variable {ι : Type} {Other : OracleSpec ι} {Result : Type}

/-- Append one analysis-only step at the public target position, leaving the original work unchanged. -/
def targetProbe (tpos : Result → Option (Direction × Nat)) (work : OracleComp (Spec + Other) Result) :
    OracleComp (Spec + Other) (Result × Option Material) := do
  let r ← work
  match tpos r with
  | none => pure (r, none)
  | some q => do
      let m ← (Spec + Other).query (.inl (.step q.1 q.2))
      pure (r, some m)

/-- The frozen observer checks the returned target key without receiving the hidden world. -/
noncomputable def okTarget (ok : Result → Bool) (cands : Result → List RootOutput)
    (x : Result × Option Material) : Bool :=
  ok x.1 && match x.2 with
    | none => true
    | some m => !decide (m.1 ∈ cands x.1)

/-- Interpreting the final probe only attaches the target material from this same world. -/
theorem targetProbe_run (source : FixedHkdfSha512NoSaltSource) (world : World) (stop : Direction → Nat)
    (other : QueryImpl Other ProbComp) (tpos : Result → Option (Direction × Nat))
    (work : OracleComp (Spec + Other) Result) :
    simulateQ (impl source world stop + other) (targetProbe tpos work) =
      (fun r => (r, targetMaterial source world tpos r)) <$>
        simulateQ (impl source world stop + other) work := by
  simp only [targetProbe, simulateQ_bind, map_eq_bind_pure_comp]
  congr 1
  funext r
  cases h : tpos r <;>
    simp [h, targetMaterial, QueryImpl.add_apply_inl, impl]
  rfl

/-- The frozen event of the probed run equals the original event with its target-key conjunct retained. -/
theorem targetProbe_world (source : FixedHkdfSha512NoSaltSource) (world : World) (stop : Direction → Nat)
    (other : QueryImpl Other ProbComp) (tpos : Result → Option (Direction × Nat))
    (work : OracleComp (Spec + Other) Result) (ok : Result → Bool)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) :
    event source world (okTarget ok cands) (fun d x => span d x.1) (fun x => cands x.1) <$>
        simulateQ (impl source world stop + other) (targetProbe tpos work) =
      eventK source world ok span cands tpos <$>
        simulateQ (impl source world stop + other) work := by
  rw [targetProbe_run, Functor.map_map]
  congr 1
  funext r
  cases h : tpos r <;>
    simp [eventK, event, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event,
      okTarget, targetMaterial, keyFree, keyAt, h, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  rfl

/-- For every sampler, the frozen game of the probed work is exactly the game retaining the target-key exclusion. -/
theorem targetProbe_game (source : FixedHkdfSha512NoSaltSource) (sample : ProbComp World)
    (other : QueryImpl Other ProbComp) (work : OracleComp (Spec + Other) Result)
    (stop : Direction → Nat) (ok : Result → Bool) (span : Direction → Result → Nat)
    (cands : Result → List RootOutput) (tpos : Result → Option (Direction × Nat)) :
    game source sample other (targetProbe tpos work) stop (okTarget ok cands)
        (fun d x => span d x.1) (fun x => cands x.1) =
      (do
        let world ← sample
        eventK source world ok span cands tpos <$>
          simulateQ (impl source world stop + other) work) := by
  simp only [game, targetProbe_world]

/-- Mapping the original result commutes with probing its induced target position. -/
theorem targetProbe_map {α : Type} (tpos : Result → Option (Direction × Nat)) (f : α → Result)
    (work : OracleComp (Spec + Other) α) :
    targetProbe tpos (f <$> work) = Prod.map f id <$> targetProbe (tpos ∘ f) work := by
  simp only [targetProbe, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  congr 1
  funext r
  cases tpos (f r) <;> simp [Function.comp_def]

/-- Every probed outcome comes from the same unprobed outcome and carries its exact world material. -/
theorem targetProbe_support (source : FixedHkdfSha512NoSaltSource) (world : World) (stop : Direction → Nat)
    (other : QueryImpl Other ProbComp) (tpos : Result → Option (Direction × Nat))
    (work : OracleComp (Spec + Other) Result) (z : Result × Option Material)
    (hz : z ∈ support (simulateQ (impl source world stop + other) (targetProbe tpos work))) :
    z.1 ∈ support (simulateQ (impl source world stop + other) work) ∧
      z.2 = targetMaterial source world tpos z.1 := by
  rw [targetProbe_run] at hz
  obtain ⟨r, hr, rfl⟩ := mem_support_map_peel _ _ hz
  exact ⟨hr, rfl⟩

/-- Appending the target material preserves the existing candidate-count bound in every world. -/
theorem targetProbe_bounded (source : FixedHkdfSha512NoSaltSource) (stop : Direction → Nat)
    (other : QueryImpl Other ProbComp) (tpos : Result → Option (Direction × Nat))
    (work : OracleComp (Spec + Other) Result) (cands : Result → List RootOutput) (qCand : Nat)
    (bounded : ∀ world r, r ∈ support (simulateQ (impl source world stop + other) work) →
      (cands r).length ≤ qCand) :
    ∀ world z, z ∈ support (simulateQ (impl source world stop + other) (targetProbe tpos work)) →
      (cands z.1).length ≤ qCand := by
  exact fun world z hz => bounded world z.1 (targetProbe_support source world stop other tpos work z hz).1

/-- The interpreted probe has exactly the original total query bound, with no additional query. -/
theorem targetProbe_queries (source : FixedHkdfSha512NoSaltSource) (world : World) (stop : Direction → Nat)
    (other : QueryImpl Other ProbComp) (tpos : Result → Option (Direction × Nat))
    (work : OracleComp (Spec + Other) Result) (qWork : Nat)
    (workBound : (simulateQ (impl source world stop + other) work).IsTotalQueryBound qWork) :
    (simulateQ (impl source world stop + other) (targetProbe tpos work)).IsTotalQueryBound qWork := by
  rw [targetProbe_run]
  exact (isQueryBound_map_iff _ _ _ _ _).mpr workBound

/-- Candidate bounds pass through the unchanged positive-stop bridge to the frozen core service. -/
theorem targetProbe_core_bounded (source : FixedHkdfSha512NoSaltSource) (stop : Direction → Nat)
    (positive : ∃ d, stop d ≠ 0) (other : QueryImpl Other ProbComp)
    (tpos : Result → Option (Direction × Nat)) (work : OracleComp (Spec + Other) Result)
    (cands : Result → List RootOutput) (qCand : Nat)
    (bounded : ∀ world r, r ∈ support (simulateQ (impl source world stop + other) work) →
      (cands r).length ≤ qCand) :
    ∀ world z, z ∈ support
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.impl source world stop + other)
          (simulateQ toCore (targetProbe tpos work))) →
      (cands z.1).length ≤ qCand := by
  intro world z hz
  rw [← run_core source world stop positive other (targetProbe tpos work)] at hz
  exact targetProbe_bounded source stop other tpos work cands qCand bounded world z hz

/-- The positive-stop core bridge preserves the same interpreted total query bound. -/
theorem targetProbe_core_queries (source : FixedHkdfSha512NoSaltSource) (stop : Direction → Nat)
    (positive : ∃ d, stop d ≠ 0) (other : QueryImpl Other ProbComp)
    (tpos : Result → Option (Direction × Nat)) (work : OracleComp (Spec + Other) Result) (qWork : Nat)
    (workBound : ∀ world, (simulateQ (impl source world stop + other) work).IsTotalQueryBound qWork) :
    ∀ world,
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.impl source world stop + other)
        (simulateQ toCore (targetProbe tpos work))).IsTotalQueryBound qWork := by
  intro world
  rw [← run_core source world stop positive other (targetProbe tpos work)]
  exact targetProbe_queries source world stop other tpos work qWork (workBound world)

end Probe

/-- Retaining the target-key exclusion still implies the original root and lineage event. -/
theorem eventK_event {Result : Type} (source : FixedHkdfSha512NoSaltSource) (world : World)
    (ok : Result → Bool) (span : Direction → Result → Nat) (cands : Result → List RootOutput)
    (tpos : Result → Option (Direction × Nat)) (r : Result)
    (h : eventK source world ok span cands tpos r = true) : event source world ok span cands r = true := by
  exact (Bool.and_eq_true_iff.mp h).1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.keyAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.keyAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.keyFree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.keyFree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.eventK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.eventK

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetMaterial' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetMaterial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.okTarget' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.okTarget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_game' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_game

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_map' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_bounded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_core_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_core_bounded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_core_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_core_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.eventK_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.eventK_event
