-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorldEvent
/-! Exact keyed partitions are lifted through the same world sampler and unchanged client computation. The final material probe and every original event factor remain in all summands. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld
open PqxdhJointKdfGame PqxdhSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService
variable {ι J X : Type} {Other : OracleSpec ι} [Fintype J]

/-- A pointwise finite partition of the entire keyed event lifts through the original probed service game. -/
theorem keyed_game_split (source : FixedHkdfSha512NoSaltSource) (sample : ProbComp World)
    (other : QueryImpl Other ProbComp) (work : OracleComp (Spec + Other) X)
    (stop : Direction → Nat) (ok : X → Bool) (span : Direction → X → Nat)
    (cands : X → List RootOutput) (position : X → Option (Direction × Nat))
    (parts : J → X → Bool)
    (partition : ∀ world point,
      (if eventK source world ok span cands position point then 1 else 0 : ENNReal) =
        ∑ choice, if eventK source world (fun x => ok x && parts choice x) span cands position point then 1 else 0) :
    𝒟[game source sample other (targetProbe position work) stop (okTarget ok cands)
      (fun d x => span d x.1) (fun x => cands x.1)] {true} =
    ∑ choice, 𝒟[game source sample other (targetProbe position work) stop
      (okTarget (fun x => ok x && parts choice x) cands)
      (fun d x => span d x.1) (fun x => cands x.1)] {true} := by
  simp only [targetProbe_game]
  refine RegistrationNativePlatformPublicAdapterLiveFsSkeleton.split_bind sample _ _ fun world _ => ?_
  exact RegistrationNativePlatformPublicAdapterLiveFsSkeleton.split_map
    (simulateQ (impl source world stop + other) work) _ _ fun point _ => partition world point

/-- Finite public positions split the same probed service game without discharging any secret-key condition. -/
theorem record_game_split (source : FixedHkdfSha512NoSaltSource) (sample : ProbComp World)
    (other : QueryImpl Other ProbComp) (work : OracleComp (Spec + Other) X)
    (stop : Direction → Nat) (ok : X → Bool) (span : Direction → X → Nat)
    (cands : X → List RootOutput) (position : X → Option (Direction × Nat)) (D : Nat)
    (covered : ∀ point, ok point = true → ∃ direction depth, depth < D ∧ position point = some (direction, depth)) :
    𝒟[game source sample other (targetProbe position work) stop (okTarget ok cands)
      (fun d x => span d x.1) (fun x => cands x.1)] {true} =
    ∑ choice : Direction × Fin D,
      𝒟[game source sample other (targetProbe position work) stop
        (okTarget (fun x => ok x && decide (position x = some (choice.1, choice.2.val))) cands)
        (fun d x => span d x.1) (fun x => cands x.1)] {true} := by
  refine keyed_game_split source sample other work stop ok span cands position _ ?_
  intro world point
  simp only [keyed_selector]
  exact position_indicator D _ _ fun accepted =>
    covered point (keyed_ok source world ok span cands position point accepted)

/-- At one common stop, an above event is the exact interval sum of the keyed exact-position games. -/
theorem interval_game_split (source : FixedHkdfSha512NoSaltSource) (sample : ProbComp World)
    (other : QueryImpl Other ProbComp) (work : OracleComp (Spec + Other) X)
    (stop : Direction → Nat) (ok : X → Bool) (span : Direction → X → Nat)
    (cands : X → List RootOutput) (position : X → Option (Direction × Nat))
    (direction : Direction) (lower D : Nat)
    (covered : ∀ point, ok point = true → ∃ selected depth, depth < D ∧ position point = some (selected, depth)) :
    𝒟[game source sample other (targetProbe position work) stop
      (okTarget (fun x => ok x && (position x).any (fun q => decide (q.1 = direction ∧ lower ≤ q.2))) cands)
      (fun d x => span d x.1) (fun x => cands x.1)] {true} =
    ∑ choice : ↥(Finset.Ico lower D),
      𝒟[game source sample other (targetProbe position work) stop
        (okTarget (fun x => ok x && decide (position x = some (direction, choice.val))) cands)
        (fun d x => span d x.1) (fun x => cands x.1)] {true} := by
  simp only [targetProbe_game]
  refine RegistrationNativePlatformPublicAdapterLiveFsSkeleton.split_bind sample _ _ fun world _ => ?_
  refine RegistrationNativePlatformPublicAdapterLiveFsSkeleton.split_map
    (simulateQ (impl source world stop + other) work) _ _ fun point _ => ?_
  simp only [keyed_selector]
  exact interval_indicator D lower direction _ _ fun accepted =>
    covered point (keyed_ok source world ok span cands position point accepted)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.keyed_game_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.keyed_game_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.record_game_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.record_game_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.interval_game_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.interval_game_split
