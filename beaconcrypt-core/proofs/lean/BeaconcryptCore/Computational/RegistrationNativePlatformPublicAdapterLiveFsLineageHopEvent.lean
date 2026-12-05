-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHopRouting
/-! The original keyed World event factors into the selected lineage event and the unchanged root/opposite-lineage exclusions. The factor adds no candidates and is independent of the selected eager list. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt)
open RegistrationNativePlatformPublicAdapterLiveFsStartHop (Context worldOf)
variable {Result : Type}

/-- Every root and opposite-lineage exclusion retained outside the selected lineage game. -/
def RemainingBad (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (context : Context) (span : Direction → Result → Nat) (cands : Result → List RootOutput)
    (result : Result) : Prop :=
  context.1 ∈ cands result ∨ ∃ index, index < span (opposite direction) result ∧
    chainAt source context.2.1 context.2.2 index ∈ cands result

open Classical in
/-- The original caller decision, including its target-key test, and every nonselected exclusion. -/
noncomputable def restOk (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (context : Context) (ok : Result → Bool) (span : Direction → Result → Nat)
    (cands : Result → List RootOutput) (result : Result) : Bool :=
  ok result && !decide (RemainingBad source direction context span cands result)

/-- The full original bad event is exactly the nonselected failure or the selected lineage failure. -/
theorem bad_lineage (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (context : Context) (start : RootOutput) (cells : List FullOutput)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) (result : Result) :
    ((worldOf direction context start cells).root ∈ cands result ∨ ∃ selected index,
      index < span selected result ∧ chainAt source
        ((worldOf direction context start cells).start selected)
        ((worldOf direction context start cells).cells selected) index ∈ cands result) ↔
    RemainingBad source direction context span cands result ∨
      ∃ index, index < span direction result ∧ chainAt source start cells index ∈ cands result := by
  constructor
  · rintro (seen | ⟨selected, index, depth, seen⟩)
    · exact Or.inl (Or.inl seen)
    · by_cases same : selected = direction
      · subst selected
        exact Or.inr ⟨index, depth, by simpa [worldOf] using seen⟩
      · have atOpposite := eq_opposite same
        subst selected
        exact Or.inl (Or.inr ⟨index, depth, by simpa [worldOf, opposite_ne] using seen⟩)
  · rintro (remaining | ⟨index, depth, seen⟩)
    · rcases remaining with seen | ⟨index, depth, seen⟩
      · exact Or.inl seen
      · exact Or.inr ⟨opposite direction, index, depth, by simpa [worldOf, opposite_ne] using seen⟩
    · exact Or.inr ⟨direction, index, depth, by simpa [worldOf] using seen⟩

/-- The keyed World event is exactly the original single-lineage event with all remaining tests in its observer. -/
theorem event_lineage (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (context : Context) (start : RootOutput) (cells : List FullOutput) (ok : Result → Bool)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) (result : Result) :
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.event source (worldOf direction context start cells) ok span cands result =
      RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.event (chainAt source start cells) (restOk source direction context ok span cands)
        (span direction) cands result := by
  apply Bool.eq_iff_iff.mpr
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.event, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event,
    RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.event, restOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  simp only [bad_lineage source direction context start cells span cands result, not_or, and_assoc]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.RemainingBad' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.RemainingBad

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.restOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.restOk

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.bad_lineage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.bad_lineage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.event_lineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.event_lineage
